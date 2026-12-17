// loanr keeper core: health math, liquidation planning and instruction building (no network).
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
export const web3 = require("@solana/web3.js");
export const spl = require("@solana/spl-token");
export const L = await import("./lib/src/index.ts");
const { PublicKey, SystemProgram, ComputeBudgetProgram } = web3;

export const LIQ = { 0: 0.78, 1: 0.85 };
export const BONUS = { 0: 0.05, 1: 0.04 };
export const POS_SEED = "loanr-position-v1";
export const SYM = { 0: "SOL", 1: "USDC" };
export const toNum = (v, a) => Number(v) / 10 ** L.DECIMALS[a];

/** Pyth PriceUpdateV2 account (as the app decodes it). */
export function decodePrice(data, now = Math.floor(Date.now() / 1000)) {
  const b = Buffer.from(data);
  if (b.length < 101) return null;
  const o = b[40] === 1 ? 41 : 42;
  const expo = b.readInt32LE(o + 48);
  const price = Number(b.readBigInt64LE(o + 32)) * 10 ** expo;
  const conf = Number(b.readBigUInt64LE(o + 40)) * 10 ** expo;
  const t = Number(b.readBigInt64LE(o + 52));
  return { price, conf, t, age: now - t, confPct: price > 0 ? (conf / price) * 100 : 999 };
}

/** Health of every position: liqUsd / debtUsd (below 1 = liquidatable), on the market accrued to now. */
export function assess(raw, now, positions, px) {
  let m; try { m = L.accrueMarket(raw, BigInt(now)); } catch { m = raw; }
  return positions.map(({ pubkey, state }) => {
    const supplied = { 0: 0n, 1: 0n }, debt = { 0: 0n, 1: 0n };
    let liqUsd = 0, debtUsd = 0;
    for (const a of [0, 1]) {
      supplied[a] = L.sharesToAmount(m.reserves[a], state.shares[a]);
      debt[a] = L.currentDebt(m.reserves[a], state.debtPrincipal[a], state.debtIndex[a]);
      liqUsd += toNum(supplied[a], a) * px[a] * LIQ[a];
      debtUsd += toNum(debt[a], a) * px[a];
    }
    const health = debtUsd > 0 ? liqUsd / debtUsd : Infinity;
    return { pubkey, state, supplied, debt, liqUsd, debtUsd, health, liquidatable: debtUsd > 0 && debtUsd > liqUsd };
  });
}

/**
 * Plan one liquidation: the debt asset with the biggest USD debt whose opposite asset has collateral shares,
 * repay = 50% of the debt at the market's last touch (as the app sizes it), capped by what the keeper can spend.
 * keeper: { pubkey, spend: {0: lamports usable, 1: usdc units}, owesSol, owesUsdc }
 */
export function plan(row, raw, keeper, px, minUsd = 0.1) {
  if (row.state.owner.equals(keeper.pubkey)) return { skip: "own position" };
  if (row.state.shares[0] + row.state.shares[1] === 0n) return { skip: "no collateral left (bad debt)" };
  const opts = [0, 1].filter((a) => row.debt[a] > 0n && row.state.shares[1 - a] > 0n)
    .sort((a, b) => toNum(row.debt[b], b) * px[b] - toNum(row.debt[a], a) * px[a]);
  if (!opts.length) return { skip: "no debt/collateral pair" };
  const debtAsset = opts[0], colAsset = 1 - debtAsset;
  if (keeper.owes && keeper.owes[colAsset]) return { skip: "keeper owes " + SYM[colAsset] };
  const floor = L.currentDebt(raw.reserves[debtAsset], row.state.debtPrincipal[debtAsset], row.state.debtIndex[debtAsset]);
  let repay = (floor * 5000n) / 10000n;
  if (repay === 0n) repay = floor;
  const full = repay;
  const have = keeper.spend[debtAsset] > 0n ? keeper.spend[debtAsset] : 0n;
  if (have < repay) repay = have;
  const repayUsd = toNum(repay, debtAsset) * px[debtAsset];
  if (repay === 0n || repayUsd < minUsd) return { skip: "keeper needs " + SYM[debtAsset] + " (has " + toNum(have, debtAsset) + ", wants " + toNum(full, debtAsset) + ")", debtAsset, colAsset, full };
  return { debtAsset, colAsset, repay, full, repayUsd, capped: repay < full };
}

/**
 * Instructions for one liquidation.
 * k: { pubkey, position, positionInfo (AccountInfo|null), usdcAta, wsolAta, wsolExists, wsolBal (bigint), rent }
 */
export function buildIxs(handle, target, p, k, prices = {}) {
  const ixs = [ComputeBudgetProgram.setComputeUnitLimit({ units: 400000 }), ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 20000 })];
  const info = k.positionInfo;
  if (!info) {
    ixs.push(SystemProgram.createAccountWithSeed({ fromPubkey: k.pubkey, basePubkey: k.pubkey, seed: POS_SEED, newAccountPubkey: k.position, lamports: k.rent, space: L.POSITION_SIZE, programId: handle.programId }));
  } else if (info.owner.equals(SystemProgram.programId) && info.data.length === 0) {
    if (info.lamports < k.rent) ixs.push(SystemProgram.transfer({ fromPubkey: k.pubkey, toPubkey: k.position, lamports: k.rent - info.lamports }));
    ixs.push(SystemProgram.allocate({ accountPubkey: k.position, basePubkey: k.pubkey, seed: POS_SEED, space: L.POSITION_SIZE, programId: handle.programId }));
  } else if (!(info.owner.equals(handle.programId) && info.data.length === L.POSITION_SIZE)) {
    throw new Error("keeper position address unusable");
  }
  let token, closeAfter = false;
  if (p.debtAsset === 0) {
    token = k.wsolAta;
    closeAfter = !k.wsolExists;
    ixs.push(spl.createAssociatedTokenAccountIdempotentInstruction(k.pubkey, token, k.pubkey, L.WSOL_MINT));
    const need = p.repay > (k.wsolBal ?? 0n) ? p.repay - (k.wsolBal ?? 0n) : 0n;
    if (need > 0n) ixs.push(...L.wrapSolIxs(k.pubkey, token, need));
  } else token = k.usdcAta;
  ixs.push(L.liquidateIx(handle, { liquidator: k.pubkey, position: target, liquidatorPosition: k.position, debtAsset: p.debtAsset, collateralAsset: p.colAsset, liquidatorDebtToken: token, amount: p.repay, ...prices }));
  if (closeAfter) ixs.push(spl.createCloseAccountInstruction(token, k.pubkey, k.pubkey));
  return ixs;
}
