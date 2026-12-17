// LiteSVM test of the keeper's liquidation path against the real mainnet program binary (sha256 e9df355e...).
import assert from "node:assert/strict";
import { L, web3, spl, assess, plan, buildIxs, decodePrice, POS_SEED } from "./core.mjs";
const { Env } = await import("./lib/test/env.ts");
const { Keypair, PublicKey } = web3;
const { ACCOUNT_SIZE } = spl;
const SOL = 1_000_000_000n, USD = 1_000_000n;
const out = [];
const ok = (s) => { out.push("PASS " + s); console.log("PASS " + s); };

function setup() {
  const e = new Env();
  const kp = { market: Keypair.generate(), solVault: Keypair.generate(), usdcVault: Keypair.generate() };
  const made = L.createMarketIxs({ programId: e.programId, payer: e.payer.publicKey, ...kp, usdcMint: e.usdcMint, marketRent: e.rent(L.MARKET_SIZE), tokenAccountRent: e.rent(ACCOUNT_SIZE) });
  assert.equal(e.send(made.instructions, made.signers), null);
  return { e, m: made.market };
}
function positionsOf(e, keys) { return keys.map((pubkey) => ({ pubkey, state: L.decodePosition(e.data(pubkey)) })); }
function pxOf(e) { const now = Number(e.now()); return { 0: decodePrice(e.data(e.pyth[0]), now).price, 1: decodePrice(e.data(e.pyth[1]), now).price }; }
async function keeperCtx(e, m, keeper, usdcTok) {
  const position = await PublicKey.createWithSeed(keeper.publicKey, POS_SEED, e.programId);
  const acct = e.svm.getAccount(position.toBase58());
  const wsolAta = spl.getAssociatedTokenAddressSync(L.WSOL_MINT, keeper.publicKey);
  return { pubkey: keeper.publicKey, position, positionInfo: acct.exists ? { owner: new PublicKey(acct.programAddress), data: acct.data, lamports: Number(acct.lamports) } : null,
    usdcAta: usdcTok, wsolAta, wsolExists: false, wsolBal: 0n, rent: e.rent(L.POSITION_SIZE) };
}

// ---- A: USDC debt, SOL collateral, SOL price drops
{
  const { e, m } = setup();
  const prices = { pythSol: e.pyth[0], pythUsdc: e.pyth[1] };
  e.setPrice(0, 150); e.setPrice(1, 1);
  const rentPos = e.rent(L.POSITION_SIZE);
  const sup = e.user(); const supTok = e.token(e.usdcMint, sup.publicKey, 10_000n * USD); const supPos = Keypair.generate();
  let o = L.openPositionAndDepositIxs(m, { owner: sup.publicKey, position: supPos, asset: 1, userToken: supTok, amount: 10_000n * USD, positionRent: rentPos });
  assert.equal(e.send(o.instructions, [sup, ...o.signers], sup), null);
  const bor = e.user(20); const borSol = e.token(L.WSOL_MINT, bor.publicKey, 0n); const borPos = Keypair.generate();
  o = L.openPositionAndDepositIxs(m, { owner: bor.publicKey, position: borPos, asset: 0, userToken: borSol, amount: 10n * SOL, positionRent: rentPos });
  assert.equal(e.send([...L.wrapSolIxs(bor.publicKey, borSol, 10n * SOL), ...o.instructions], [bor, ...o.signers], bor), null);
  const borUsdc = e.token(e.usdcMint, bor.publicKey, 0n);
  assert.equal(e.send([L.borrowIx(m, { owner: bor.publicKey, position: borPos.publicKey, asset: 1, userToken: borUsdc, amount: 1000n * USD, ...prices })], [bor], bor), null);

  const keeper = e.user(1); const kUsdc = e.token(e.usdcMint, keeper.publicKey, 300n * USD);
  // healthy: scan finds nothing to do
  let rows = assess(L.decodeMarket(e.data(m.market)), e.now(), positionsOf(e, [supPos.publicKey, borPos.publicKey]), pxOf(e));
  assert.equal(rows.filter((r) => r.liquidatable).length, 0);
  ok("A healthy at $150: 0 liquidatable, worst health " + Math.min(...rows.map((r) => r.health)).toFixed(3));
  // a forced liquidation on a healthy position is refused by the program (NotLiquidatable = 10)
  let k = await keeperCtx(e, m, keeper, kUsdc);
  const forced = buildIxs(m, borPos.publicKey, { debtAsset: 1, colAsset: 0, repay: 10n * USD }, k, prices);
  assert.equal(e.send(forced, [keeper], keeper), 10);
  ok("A forced liquidation of a healthy position -> program error 10 NotLiquidatable");

  e.setPrice(0, 120); e.setPrice(1, 1);
  const raw = L.decodeMarket(e.data(m.market));
  rows = assess(raw, e.now(), positionsOf(e, [supPos.publicKey, borPos.publicKey]), pxOf(e));
  const bad = rows.filter((r) => r.liquidatable);
  assert.equal(bad.length, 1); assert.ok(bad[0].pubkey.equals(borPos.publicKey));
  const p = plan(bad[0], raw, { pubkey: keeper.publicKey, spend: { 0: 0n, 1: e.balance(kUsdc) } }, pxOf(e));
  assert.equal(p.debtAsset, 1); assert.equal(p.colAsset, 0);
  assert.equal(p.repay, 300n * USD, "capped by keeper balance"); assert.ok(p.capped);
  ok("A at $120: health " + bad[0].health.toFixed(3) + ", plan repay " + Number(p.repay) / 1e6 + " USDC (capped from " + Number(p.full) / 1e6 + ")");
  k = await keeperCtx(e, m, keeper, kUsdc);
  assert.equal(e.send(buildIxs(m, borPos.publicKey, p, k, prices), [keeper], keeper), null);
  const kp = L.decodePosition(e.data(k.position));
  assert.ok(kp.owner.equals(keeper.publicKey));
  assert.equal(e.balance(kUsdc), 0n);
  assert.equal(kp.shares[0], 2_625_000_000n, "300 x 1.05 / 120 = 2.625 SOL of shares");
  ok("A liquidation sent: keeper seed position created, paid 300 USDC, got " + Number(kp.shares[0]) / 1e9 + " SOL of supply shares");
  // second liquidation into the now-existing keeper position
  const k2Usdc = e.token(e.usdcMint, keeper.publicKey, 50n * USD);
  const raw2 = L.decodeMarket(e.data(m.market));
  rows = assess(raw2, e.now(), positionsOf(e, [borPos.publicKey]), pxOf(e));
  if (rows[0].liquidatable) {
    const p2 = plan(rows[0], raw2, { pubkey: keeper.publicKey, spend: { 0: 0n, 1: 50n * USD } }, pxOf(e));
    k = await keeperCtx(e, m, keeper, k2Usdc);
    assert.equal(e.send(buildIxs(m, borPos.publicKey, p2, k, prices), [keeper], keeper), null);
    ok("A second liquidation into the existing keeper position: ok, health now " + assess(L.decodeMarket(e.data(m.market)), e.now(), positionsOf(e, [borPos.publicKey]), pxOf(e))[0].health.toFixed(3));
  } else ok("A after first liquidation position healthy again (" + rows[0].health.toFixed(3) + ")");
  // stale price -> program refuses (StalePrice = 7)
  e.warp(61n);
  const k3Usdc = e.token(e.usdcMint, keeper.publicKey, 10n * USD);
  k = await keeperCtx(e, m, keeper, k3Usdc);
  assert.equal(e.send(buildIxs(m, borPos.publicKey, { debtAsset: 1, colAsset: 0, repay: 5n * USD }, k, prices), [keeper], keeper), 7);
  ok("A stale price (61 s) -> program error 7 StalePrice, keeper must wait for a fresh feed");
}

// ---- B: SOL debt, USDC collateral, SOL price rises; keeper wraps SOL
{
  const { e, m } = setup();
  const prices = { pythSol: e.pyth[0], pythUsdc: e.pyth[1] };
  e.setPrice(0, 100); e.setPrice(1, 1);
  const rentPos = e.rent(L.POSITION_SIZE);
  const sup = e.user(50); const supSol = e.token(L.WSOL_MINT, sup.publicKey, 0n); const supPos = Keypair.generate();
  let o = L.openPositionAndDepositIxs(m, { owner: sup.publicKey, position: supPos, asset: 0, userToken: supSol, amount: 20n * SOL, positionRent: rentPos });
  assert.equal(e.send([...L.wrapSolIxs(sup.publicKey, supSol, 20n * SOL), ...o.instructions], [sup, ...o.signers], sup), null);
  const bor = e.user(2); const borTok = e.token(e.usdcMint, bor.publicKey, 1000n * USD); const borPos = Keypair.generate();
  o = L.openPositionAndDepositIxs(m, { owner: bor.publicKey, position: borPos, asset: 1, userToken: borTok, amount: 1000n * USD, positionRent: rentPos });
  assert.equal(e.send(o.instructions, [bor, ...o.signers], bor), null);
  const borSol = e.token(L.WSOL_MINT, bor.publicKey, 0n);
  // max borrow at 75%? borrow 7 SOL = $700 against $1000 USDC
  let err = e.send([L.borrowIx(m, { owner: bor.publicKey, position: borPos.publicKey, asset: 0, userToken: borSol, amount: 7n * SOL, ...prices })], [bor], bor);
  if (err !== null) err = e.send([L.borrowIx(m, { owner: bor.publicKey, position: borPos.publicKey, asset: 0, userToken: borSol, amount: 6n * SOL, ...prices })], [bor], bor);
  assert.equal(err, null);
  e.setPrice(0, 150); e.setPrice(1, 1);
  const raw = L.decodeMarket(e.data(m.market));
  const rows = assess(raw, e.now(), positionsOf(e, [supPos.publicKey, borPos.publicKey]), pxOf(e));
  const bad = rows.filter((r) => r.liquidatable);
  assert.equal(bad.length, 1);
  const keeper = e.user(5);
  const spendSol = 2n * SOL;
  const p = plan(bad[0], raw, { pubkey: keeper.publicKey, spend: { 0: spendSol, 1: 0n } }, pxOf(e));
  assert.equal(p.debtAsset, 0); assert.equal(p.colAsset, 1);
  const k = await keeperCtx(e, m, keeper, spl.getAssociatedTokenAddressSync(e.usdcMint, keeper.publicKey));
  const before = e.svm.getBalance(keeper.publicKey.toBase58());
  assert.equal(e.send(buildIxs(m, borPos.publicKey, p, k, prices), [keeper], keeper), null);
  const after = e.svm.getBalance(keeper.publicKey.toBase58());
  const kp = L.decodePosition(e.data(k.position));
  assert.equal(e.svm.getAccount(k.wsolAta.toBase58()).exists, false, "temporary wSOL account closed");
  ok("B at SOL $150: health " + bad[0].health.toFixed(3) + ", keeper wrapped and repaid " + Number(p.repay) / 1e9 + " SOL, got " + Number(kp.shares[1]) / 1e6 + " USDC of supply shares, wSOL closed, SOL spent " + Number(before - after) / 1e9);
}
console.log("ALL " + out.length + " CHECKS PASSED");
