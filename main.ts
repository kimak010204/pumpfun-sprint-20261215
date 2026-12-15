// Broad-demand ladder with proof-gated pyramiding for the pumpfun-replay/v2 harness.
//
// Protocol recap: the harness opens with a hello message (capital, caps, latency in
// slots, fees), then sends one batch per slot that carries events. Each batch holds
// that slot's chain events, the fills of orders decided latency_slots earlier, marks
// for held coins, and the account. We answer every batch with a reply listing our
// orders for that slot; an order decided on slot s fills at slot s + latency_slots.
// The bot is fully deterministic: it reads no clock, no environment, no randomness,
// and no files. All state below is derived from the hello and the batches alone.
//
// Strategy shape (positive skew by construction):
//   1. Probe small. A coin earns a tiny first buy only when demand is broad (many
//      distinct buyers in a recent slot window), one-sided (buy volume dominates
//      sell volume, no single wallet dominating), and fast (the real SOL reserve
//      has grown sharply over a short lookback) while price sits near its peak.
//      Most probes fail; each failure is deliberately cheap.
//   2. Pyramid only on proof. Adds are gated on the position already being well
//      in profit and on the reserve making fresh progress since the last add.
//      Add size rides the per-batch cap (a fixed share of the real reserve), so
//      exposure grows exactly when the curve itself is growing.
//   3. Harvest in stages and cut fast. Fractions are sold at profit multiples,
//      a trailing reserve-drop exit protects proven winners, and a hard stop,
//      a stall exit, and a time stop free the five position slots quickly.
//   4. Equity breaker. If marked equity draws down far from its peak, order
//      sizes shrink until the book recovers, keeping max drawdown far from
//      the guardrail while leaving the right tail open.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

// ---- parameters (chosen on a stability plateau, not a dev-window spike) ----
const P = {
  // entry probe
  minReserve: 5.5, // SOL of real reserve before a coin is considered
  maxReserve: 35, // do not start chasing late
  minTrades: 22,
  winSlots: 180, // breadth window, in slots
  minBuyersWin: 13, // distinct buyers inside the window
  buyShareMin: 0.65, // buy volume share of window volume
  maxSingleShare: 0.48, // largest single buyer share of window buy volume
  velSlots: 95, // reserve-growth lookback, in slots
  velMin: 0.6, // required reserve growth over the lookback
  ageMaxSlots: 9200, // ignore stale coins
  nearPeakFrac: 0.92, // reserve must be at least this share of its peak
  probeFracCap: 0.17, // probe size as a share of the per-batch buy cap
  cooldownSlots: 365, // no re-entry right after an exit
  // pyramiding adds
  addEverySlots: 10, // minimum slot gap between adds on one coin
  addMinGrowth: 0.03, // reserve must be up this much since the last add
  addMinGain: 1.29, // position must be at least this multiple of cost
  maxAdds: 35,
  maxCostPerCoin: 4.4, // SOL of total cost per coin
  addFracCap: 0.88, // add size as a share of the per-batch buy cap
  addMaxReserve: 82.0, // stop adding near curve completion
  // exits
  stopPriceRatio: 0.79, // sell all at this share of average cost price
  trailReserveDrop: 0.14, // trailing exit: reserve down this share from peak
  trailArmGain: 1.56, // trailing exit arms only once this far in profit
  stallSlots: 370, // no progress for this long ...
  stallMinGain: 1.16, // ... and below this gain means exit
  timeStopSlots: 950, // hard holding limit
  harvest: [
    { gain: 1.57, frac: 0.22 },
    { gain: 2.21, frac: 0.29 },
    { gain: 4.0, frac: 0.28 },
  ],
  // risk
  breakerDrawdown: 0.3, // equity drawdown from peak that shrinks sizes
  breakerScale: 0.51,
  lowEquity: 4.0, // SOL; below this sizes shrink too
  lowEquityScale: 0.3,
  cashBuffer: 0.2, // SOL kept unspent
  minOrderSol: 0.01, // guardrail round-trip floor
  buySlippageBps: 3500,
  sellSlippageBps: 6000,
  stopSlippageBps: 9000,
  // structural overlays (0 / 1 / huge = off, set by the sweep)
  bigSellFrac: 0, // exit all when one sell takes this share of the reserve
  costEquityFrac: 0, // per-coin cost cap as a share of marked equity
  costCapMax: 8.0,
  milestoneFrac: 0, // fraction sold at reserve milestones below
  milestoneReserves: [55, 70],
  addGainScaleMin: 1, // add size scales with profit above cost, floored here
  evictScore: 1_000_000_000, // candidate score that may evict a weak holding
  evictGain: 0.95,
  evictAgeSlots: 150,
};

const LAMPORTS = 1_000_000_000;

interface WinTrade {
  slot: number;
  quote: number; // SOL
  isBuy: boolean;
  user: string;
}

interface CoinTrack {
  createdSlot: number;
  trades: number;
  reserve: number; // latest real SOL reserve
  peakReserve: number;
  peakSlot: number;
  histSlots: number[];
  histReserve: number[];
  win: WinTrade[];
  winHead: number;
  winBuy: number;
  winSell: number;
  winBuyers: Map<string, number>;
  bigSellSlot: number;
  bigSellFrac: number;
}

interface PosMeta {
  entrySlot: number;
  peakReserve: number;
  adds: number;
  lastAddSlot: number;
  lastAddReserve: number;
  harvestStage: number;
  milestoneStage: number;
}

const tracks = new Map<string, CoinTrack>();
const metas = new Map<string, PosMeta>();
const lastExitSlot = new Map<string, number>();
const orderKind = new Map<string, { kind: string; mint: string }>();
let orderCounter = 0;
let peakEquity = 0;

function trackFor(mint: string, slot: number): CoinTrack {
  let t = tracks.get(mint);
  if (t === undefined) {
    t = {
      createdSlot: slot,
      trades: 0,
      reserve: 0,
      peakReserve: 0,
      peakSlot: slot,
      histSlots: [],
      histReserve: [],
      win: [],
      winHead: 0,
      winBuy: 0,
      winSell: 0,
      winBuyers: new Map(),
      bigSellSlot: -1_000_000_000,
      bigSellFrac: 0,
    };
    tracks.set(mint, t);
  }
  return t;
}

function reserveAgo(t: CoinTrack, slot: number, ago: number): number {
  const target = slot - ago;
  let lo = 0;
  let hi = t.histSlots.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (t.histSlots[mid] <= target) lo = mid + 1;
    else hi = mid;
  }
  if (lo === 0) return t.histReserve.length > 0 ? t.histReserve[0] : 0;
  return t.histReserve[lo - 1];
}

function pruneWindow(t: CoinTrack, slot: number): void {
  while (t.winHead < t.win.length && t.win[t.winHead].slot < slot - P.winSlots) {
    const w = t.win[t.winHead++];
    if (w.isBuy) {
      t.winBuy -= w.quote;
      const left = (t.winBuyers.get(w.user) ?? 0) - w.quote;
      if (left <= 1e-9) t.winBuyers.delete(w.user);
      else t.winBuyers.set(w.user, left);
    } else {
      t.winSell -= w.quote;
    }
  }
  if (t.winHead > 512) {
    t.win = t.win.slice(t.winHead);
    t.winHead = 0;
  }
}

function ingestBatch(batch: Batch): string[] {
  const touched: string[] = [];
  for (const e of batch.events) {
    if (e.event === 'CreateEvent') {
      const t = trackFor(e.mint, batch.slot);
      t.createdSlot = batch.slot;
    } else if (e.event === 'TradeEvent') {
      const t = trackFor(e.mint, batch.slot);
      t.reserve = Number(BigInt(e.real_quote_reserves)) / LAMPORTS;
      t.trades += 1;
      if (t.reserve > t.peakReserve) {
        t.peakReserve = t.reserve;
        t.peakSlot = batch.slot;
      }
      t.histSlots.push(batch.slot);
      t.histReserve.push(t.reserve);
      const quote = Number(BigInt(e.quote_amount)) / LAMPORTS;
      t.win.push({ slot: batch.slot, quote, isBuy: e.is_buy, user: e.user });
      if (!e.is_buy && t.reserve + quote > 0) {
        const frac = quote / (t.reserve + quote);
        if (frac > t.bigSellFrac || batch.slot - t.bigSellSlot > 10) {
          t.bigSellFrac = frac;
          t.bigSellSlot = batch.slot;
        }
      }
      if (e.is_buy) {
        t.winBuy += quote;
        t.winBuyers.set(e.user, (t.winBuyers.get(e.user) ?? 0) + quote);
      } else {
        t.winSell += quote;
      }
      touched.push(e.mint);
    }
  }
  return touched;
}

function noteFills(state: BotState, batch: Batch): void {
  for (const f of batch.fills) {
    const info = orderKind.get(f.client_id);
    if (info !== undefined) orderKind.delete(f.client_id);
    if (f.side === 'buy' && f.status === 'filled') {
      let meta = metas.get(f.mint);
      if (meta === undefined) {
        const t = tracks.get(f.mint);
        meta = {
          entrySlot: f.slot,
          peakReserve: t ? t.reserve : 0,
          adds: 0,
          lastAddSlot: -1_000_000_000,
          lastAddReserve: 0,
          harvestStage: 0,
          milestoneStage: 0,
        };
        metas.set(f.mint, meta);
      }
      meta.adds += 1;
      if (meta.lastAddReserve === 0) {
        const t = tracks.get(f.mint);
        if (t) meta.lastAddReserve = t.reserve;
        meta.lastAddSlot = f.slot;
      }
    }
    if (info && info.kind === 'harvest' && f.status !== 'filled') {
      const meta = metas.get(info.mint);
      if (meta && meta.harvestStage > 0) meta.harvestStage -= 1;
    }
    if (info && info.kind === 'milestone' && f.status !== 'filled') {
      const meta = metas.get(info.mint);
      if (meta && meta.milestoneStage > 0) meta.milestoneStage -= 1;
    }
  }
  // A coin whose position is gone and has no buy in flight is closed: start
  // its re-entry cooldown and drop its meta so a later probe starts fresh.
  for (const mint of [...metas.keys()]) {
    if (state.positions.has(mint)) continue;
    let buyPending = false;
    for (const p of state.pending.values()) {
      if (p.order.side === 'buy' && p.order.mint === mint) buyPending = true;
    }
    if (!buyPending) {
      metas.delete(mint);
      lastExitSlot.set(mint, batch.slot);
    }
  }
}

function markedEquity(state: BotState): number {
  let equity = Number(state.cash) / LAMPORTS;
  for (const [mint, holding] of state.positions) {
    const curve = state.curves.get(mint);
    if (!curve || curve.virtual_token_reserves === 0n) continue;
    // Liquidation value along the curve (our own sell moves the price), net
    // of curve fees, roughly. This is what the equity breaker watches.
    const tokens = Number(holding.token_amount);
    const grossLamports =
      (Number(curve.virtual_quote_reserves) * tokens) /
      (Number(curve.virtual_token_reserves) + tokens);
    equity += (grossLamports / LAMPORTS) * 0.9875;
  }
  return equity;
}

function gainOf(state: BotState, mint: string): number {
  const holding = state.positions.get(mint);
  const curve = state.curves.get(mint);
  if (!holding || !curve || holding.cost_lamports === 0n || curve.virtual_token_reserves === 0n) {
    return 1;
  }
  const valueLamports =
    (Number(holding.token_amount) * Number(curve.virtual_quote_reserves)) /
    Number(curve.virtual_token_reserves);
  return valueLamports / Number(holding.cost_lamports);
}

await runBot({
  onHello(state) {
    peakEquity = Number(BigInt(state.hello.capital.lamports)) / LAMPORTS;
  },

  onBatch(state, batch) {
    const slot = batch.slot;
    const touched = ingestBatch(batch);
    noteFills(state, batch);

    const equity = markedEquity(state);
    if (equity > peakEquity) peakEquity = equity;
    const drawdown = peakEquity > 0 ? 1 - equity / peakEquity : 0;
    let scale = 1;
    if (drawdown > P.breakerDrawdown) scale = Math.min(scale, P.breakerScale);
    if (equity < P.lowEquity) scale = Math.min(scale, P.lowEquityScale);

    const orders: OrderInput[] = [];
    const maxOrders = state.hello.caps.max_orders_per_batch;
    let reservedSol = 0; // buys decided in this batch, not yet in state.pending
    const freeCash = () => Number(state.freeCashLamports()) / LAMPORTS - reservedSol;

    const pushBuy = (mint: string, sol: number, kind: string): boolean => {
      if (orders.length >= maxOrders || sol < P.minOrderSol) return false;
      const lamports = BigInt(Math.floor(sol * LAMPORTS));
      if (lamports < BigInt(P.minOrderSol * LAMPORTS)) return false;
      const clientId = `b${++orderCounter}`;
      orderKind.set(clientId, { kind, mint });
      orders.push({
        side: 'buy',
        client_id: clientId,
        mint,
        quote_lamports: lamports,
        max_slippage_bps: P.buySlippageBps,
      });
      reservedSol += sol;
      return true;
    };

    const pushSell = (mint: string, frac: number, kind: string, slippageBps: number): boolean => {
      if (orders.length >= maxOrders) return false;
      const holding = state.positions.get(mint);
      if (!holding || holding.token_amount === 0n) return false;
      const tokens =
        frac >= 1 ? holding.token_amount : (holding.token_amount * BigInt(Math.round(frac * 10000))) / 10000n;
      if (tokens === 0n) return false;
      const clientId = `b${++orderCounter}`;
      orderKind.set(clientId, { kind, mint });
      orders.push({
        side: 'sell',
        client_id: clientId,
        mint,
        token_amount: tokens,
        max_slippage_bps: slippageBps,
      });
      return true;
    };

    const hasPendingSell = (mint: string): boolean => {
      for (const p of state.pending.values()) {
        if (p.order.side === 'sell' && p.order.mint === mint) return true;
      }
      return orders.some((o) => o.side === 'sell' && o.mint === mint);
    };

    // ---- manage held positions: exits first, then harvest, then adds ----
    for (const mint of [...state.positions.keys()]) {
      const curve = state.curves.get(mint);
      const track = tracks.get(mint);
      if (!curve || curve.complete || !track) continue;
      let meta = metas.get(mint);
      if (meta === undefined) {
        meta = {
          entrySlot: slot,
          peakReserve: track.reserve,
          adds: 1,
          lastAddSlot: slot,
          lastAddReserve: track.reserve,
          harvestStage: 0,
          milestoneStage: 0,
        };
        metas.set(mint, meta);
      }
      if (track.reserve > meta.peakReserve) meta.peakReserve = track.reserve;
      if (hasPendingSell(mint)) continue;

      const gain = gainOf(state, mint);
      const age = slot - meta.entrySlot;
      let exitAll = false;
      if (gain <= P.stopPriceRatio) exitAll = true;
      else if (gain >= P.trailArmGain && track.reserve <= meta.peakReserve * (1 - P.trailReserveDrop)) exitAll = true;
      else if (age > P.stallSlots && gain < P.stallMinGain && slot - track.peakSlot > P.stallSlots / 2) exitAll = true;
      else if (age > P.timeStopSlots) exitAll = true;

      if (exitAll) {
        pushSell(mint, 1, 'exit', P.stopSlippageBps);
        continue;
      }

      // A single sell that takes a large share of the reserve is distribution:
      // leave before the rest of the book does.
      if (
        P.bigSellFrac > 0 &&
        slot - track.bigSellSlot <= 3 &&
        track.bigSellFrac >= P.bigSellFrac
      ) {
        pushSell(mint, 1, 'exit', P.stopSlippageBps);
        continue;
      }

      // Reserve milestones: bank a fraction as the curve nears completion,
      // where the remaining upside compresses.
      if (P.milestoneFrac > 0 && meta.milestoneStage < P.milestoneReserves.length) {
        if (track.reserve >= P.milestoneReserves[meta.milestoneStage]) {
          if (pushSell(mint, P.milestoneFrac, 'milestone', P.sellSlippageBps)) {
            meta.milestoneStage += 1;
          }
          continue;
        }
      }

      const stage = P.harvest[meta.harvestStage];
      if (stage && gain >= stage.gain) {
        if (pushSell(mint, stage.frac, 'harvest', P.sellSlippageBps)) meta.harvestStage += 1;
        continue;
      }

      const holding = state.positions.get(mint);
      const costSol = holding ? Number(holding.cost_lamports) / LAMPORTS : 0;
      const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
      const costCap =
        P.costEquityFrac > 0
          ? Math.max(P.maxCostPerCoin, Math.min(P.costCapMax, P.costEquityFrac * equity))
          : P.maxCostPerCoin;
      if (
        meta.adds < P.maxAdds &&
        costSol < costCap &&
        track.reserve <= P.addMaxReserve &&
        slot - meta.lastAddSlot >= P.addEverySlots &&
        (meta.lastAddReserve === 0 || track.reserve >= meta.lastAddReserve * (1 + P.addMinGrowth)) &&
        gain > P.addMinGain
      ) {
        const gainScale = Math.max(P.addGainScaleMin, Math.min(1, gain - 1));
        const sol = Math.min(
          capSol * P.addFracCap * scale * gainScale,
          costCap - costSol,
          freeCash() - P.cashBuffer,
        );
        if (pushBuy(mint, sol, 'add')) {
          // Progress is measured from the reserve at decision time, so the
          // next add needs fresh reserve growth beyond this slot's level.
          meta.lastAddSlot = slot;
          meta.lastAddReserve = track.reserve;
        }
      }
    }

    // ---- new probes from coins that traded in this batch ----
    let committed = state.committedPositionCount();
    for (const o of orders) {
      if (o.side === 'buy' && !state.positions.has(o.mint)) {
        let already = false;
        for (const p of state.pending.values()) if (p.order.mint === o.mint) already = true;
        if (!already) committed += 1;
      }
    }

    {
      const candidates: { score: number; mint: string; reserve: number }[] = [];
      const seen = new Set<string>();
      for (const mint of touched) {
        if (seen.has(mint) || state.positions.has(mint)) continue;
        seen.add(mint);
        const curve = state.curves.get(mint);
        const track = tracks.get(mint);
        if (!curve || curve.complete || !track) continue;
        let pendingHere = false;
        for (const p of state.pending.values()) if (p.order.mint === mint) pendingHere = true;
        if (pendingHere) continue;
        if (slot - (lastExitSlot.get(mint) ?? -1_000_000_000) < P.cooldownSlots) continue;
        const reserve = track.reserve;
        if (reserve < P.minReserve || reserve > P.maxReserve) continue;
        if (track.trades < P.minTrades) continue;
        if (slot - track.createdSlot > P.ageMaxSlots) continue;
        if (reserve < track.peakReserve * P.nearPeakFrac) continue;

        pruneWindow(track, slot);
        const buyers = track.winBuyers.size;
        if (buyers < P.minBuyersWin) continue;
        const total = track.winBuy + track.winSell;
        if (total <= 0 || track.winBuy / total < P.buyShareMin) continue;
        let maxSingle = 0;
        for (const v of track.winBuyers.values()) if (v > maxSingle) maxSingle = v;
        if (track.winBuy > 0 && maxSingle / track.winBuy > P.maxSingleShare) continue;

        const ago = reserveAgo(track, slot, P.velSlots);
        const velocity = ago > 0 ? (reserve - ago) / Math.max(1, ago) : 0;
        if (velocity < P.velMin) continue;

        const score = velocity * 2 + buyers / 10 + track.winBuy / Math.max(0.01, track.winSell);
        candidates.push({ score, mint, reserve });
      }
      candidates.sort((a, b) => b.score - a.score);

      // Slot scarcity: a standout candidate may evict the weakest holding
      // (underwater and no longer young) so the slot recycles into strength.
      if (
        committed >= state.hello.caps.max_open_positions &&
        candidates.length > 0 &&
        candidates[0].score > P.evictScore
      ) {
        let worstMint: string | null = null;
        let worstGain = Infinity;
        for (const mint of state.positions.keys()) {
          if (hasPendingSell(mint)) continue;
          const meta = metas.get(mint);
          if (!meta || slot - meta.entrySlot <= P.evictAgeSlots) continue;
          const gain = gainOf(state, mint);
          if (gain < P.evictGain && gain < worstGain) {
            worstGain = gain;
            worstMint = mint;
          }
        }
        if (worstMint !== null) pushSell(worstMint, 1, 'exit', P.stopSlippageBps);
      }

      for (const c of candidates) {
        if (committed >= state.hello.caps.max_open_positions) break;
        const capSol = Number(state.maxBuyLamports(c.mint)) / LAMPORTS;
        const sol = Math.min(capSol * P.probeFracCap * scale, freeCash() - P.cashBuffer);
        if (pushBuy(c.mint, sol, 'probe')) committed += 1;
      }
    }

    return orders;
  },
});
