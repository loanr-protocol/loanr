// Instruction builders and account readers for the lending program.
//
// One market, two reserves: asset 0 = SOL (wrapped SOL mint), asset 1 = USDC.
// Every builder here only returns instructions; nothing is signed or sent.

import {
  PublicKey, SystemProgram, TransactionInstruction, Keypair,
  type AccountMeta, type Signer, type Connection, type VersionedTransaction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, NATIVE_MINT, ACCOUNT_SIZE,
  createInitializeAccount3Instruction, createSyncNativeInstruction,
} from "@solana/spl-token";

// ---------------------------------------------------------------- constants

export const SOL = 0;
export const USDC = 1;
export type Asset = 0 | 1;

export const OP = { InitMarket: 0, Deposit: 1, Withdraw: 2, Borrow: 3, Repay: 4, Liquidate: 5 } as const;

export const MARKET_SIZE = 216;
export const POSITION_SIZE = 128;
export const MARKET_MAGIC = 0x314b52414d524e4cn; // "LNRMARK1"
export const POSITION_MAGIC = 0x31534f50524e4cn; // "LNRPOS1"
export const U64_MAX = (1n << 64n) - 1n;
export const INDEX_ONE = 1_000_000_000_000_000n;

export const WSOL_MINT = NATIVE_MINT;
export const USDC_MINT = {
  devnet: new PublicKey("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU"),
  mainnet: new PublicKey("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"),
} as const;
export const DECIMALS: Record<Asset, number> = { 0: 9, 1: 6 };

export const PYTH_RECEIVER = new PublicKey("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
export const FEED_ID: Record<Asset, string> = {
  0: "0xef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d", // SOL/USD
  1: "0xeaa020c61cc479712813461ce153894a96a6c00b21ed0cfc2798d1f9a9e9c94a", // USDC/USD
};
/** Pyth sponsored feed accounts (shard 0). Fine for withdraw with no debt; can lag past 60 s. */
export const SPONSORED_FEED: Record<Asset, PublicKey> = {
  0: new PublicKey("7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE"),
  1: new PublicKey("Dpw1EAVrSB1ibxiDQyTAW6Zip3J4Btk2x4SgApQCeFbX"),
};

export const ERRORS: Record<number, string> = {
  1: "BadAsset", 2: "BadMint", 3: "BadVault", 4: "BadPriceOwner", 5: "BadPriceFormat",
  6: "WrongFeed", 7: "StalePrice", 8: "PriceUncertain", 9: "OverBorrowLimit",
  10: "NotLiquidatable", 11: "RepayTooLarge", 12: "NotEnoughCash", 13: "DepositCapHit",
  14: "ZeroAmount", 15: "WrongMarket", 16: "NotOwner", 17: "SameAsset", 18: "BadClock",
  19: "BadAuthority",
};
export const errorName = (code: number): string => ERRORS[code] ?? "Unknown(" + code + ")";

// ---------------------------------------------------------------- market handle

/** Everything the builders need to address one market. */
export interface Market {
  programId: PublicKey;
  market: PublicKey;
  authority: PublicKey;
  bump: number;
  solVault: PublicKey;
  usdcVault: PublicKey;
  usdcMint: PublicKey;
  tokenProgram?: PublicKey;
}

export function findAuthority(programId: PublicKey, market: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("auth"), market.toBuffer()], programId);
}

export const mintOf = (m: Market, a: Asset): PublicKey => (a === SOL ? WSOL_MINT : m.usdcMint);
export const vaultOf = (m: Market, a: Asset): PublicKey => (a === SOL ? m.solVault : m.usdcVault);
const tokenProgramOf = (m: Market) => m.tokenProgram ?? TOKEN_PROGRAM_ID;

/** Rebuild a Market handle from the market account's bytes. */
export function marketFromAccount(programId: PublicKey, market: PublicKey, data: Uint8Array, usdcMint: PublicKey): Market {
  const d = decodeMarket(data);
  return { programId, market, authority: d.authority, bump: d.bump, solVault: d.solVault, usdcVault: d.usdcVault, usdcMint };
}

// ---------------------------------------------------------------- encoding

const meta = (pubkey: PublicKey, isWritable = false, isSigner = false): AccountMeta => ({ pubkey, isWritable, isSigner });

function u64(n: bigint | number): Buffer {
  const v = BigInt(n);
  if (v < 0n || v > U64_MAX) throw new RangeError("amount out of u64 range");
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(v);
  return b;
}

function asset(a: number): Asset {
  if (a !== 0 && a !== 1) throw new RangeError("asset must be 0 (SOL) or 1 (USDC)");
  return a;
}

const amountOrAll = (v: bigint | number | "all"): bigint => (v === "all" ? U64_MAX : BigInt(v));

// ---------------------------------------------------------------- instructions

/** 0 InitMarket. The market account (216 bytes, owned by the program) and both vaults must already exist. */
export function initMarketIx(m: Market): TransactionInstruction {
  return new TransactionInstruction({
    programId: m.programId,
    keys: [
      meta(m.market, true), meta(m.authority), meta(m.solVault, true), meta(m.usdcVault, true),
      meta(WSOL_MINT), meta(m.usdcMint), meta(tokenProgramOf(m)),
    ],
    data: Buffer.from([OP.InitMarket, m.bump]),
  });
}

/** 1 Deposit. Opens the position on first use (the account must exist, zeroed, owned by the program). */
export function depositIx(m: Market, p: { owner: PublicKey; position: PublicKey; asset: Asset; userToken: PublicKey; amount: bigint | number }): TransactionInstruction {
  const a = asset(p.asset);
  return new TransactionInstruction({
    programId: m.programId,
    keys: [
      meta(p.owner, false, true), meta(m.market, true), meta(p.position, true),
      meta(mintOf(m, a)), meta(vaultOf(m, a), true), meta(p.userToken, true), meta(tokenProgramOf(m)),
    ],
    data: Buffer.concat([Buffer.from([OP.Deposit, a]), u64(p.amount)]),
  });
}

interface PricedParams {
  owner: PublicKey; position: PublicKey; asset: Asset; userToken: PublicKey;
  /** Pyth PriceUpdateV2 accounts. Defaults to the sponsored feeds. */
  pythSol?: PublicKey; pythUsdc?: PublicKey;
}

function pricedIx(m: Market, op: number, p: PricedParams, amount: bigint): TransactionInstruction {
  const a = asset(p.asset);
  return new TransactionInstruction({
    programId: m.programId,
    keys: [
      meta(p.owner, false, true), meta(m.market, true), meta(p.position, true), meta(m.authority),
      meta(mintOf(m, a)), meta(vaultOf(m, a), true), meta(p.userToken, true), meta(tokenProgramOf(m)),
      meta(p.pythSol ?? SPONSORED_FEED[SOL]), meta(p.pythUsdc ?? SPONSORED_FEED[USDC]),
    ],
    data: Buffer.concat([Buffer.from([op, a]), u64(amount)]),
  });
}

/** 2 Withdraw, in supply shares ("all" = every share). Prices are only read if the position has debt. */
export function withdrawIx(m: Market, p: PricedParams & { shares: bigint | number | "all" }): TransactionInstruction {
  return pricedIx(m, OP.Withdraw, p, amountOrAll(p.shares));
}

/** 3 Borrow, in base units of the asset. Needs fresh prices for both feeds. */
export function borrowIx(m: Market, p: PricedParams & { amount: bigint | number }): TransactionInstruction {
  return pricedIx(m, OP.Borrow, p, BigInt(p.amount));
}

/** 4 Repay any position's debt ("all" = the full debt, capped on chain). */
export function repayIx(m: Market, p: { payer: PublicKey; position: PublicKey; asset: Asset; payerToken: PublicKey; amount: bigint | number | "all" }): TransactionInstruction {
  const a = asset(p.asset);
  return new TransactionInstruction({
    programId: m.programId,
    keys: [
      meta(p.payer, false, true), meta(m.market, true), meta(p.position, true),
      meta(mintOf(m, a)), meta(vaultOf(m, a), true), meta(p.payerToken, true), meta(tokenProgramOf(m)),
    ],
    data: Buffer.concat([Buffer.from([OP.Repay, a]), u64(amountOrAll(p.amount))]),
  });
}

/** 5 Liquidate. The liquidator's own position receives collateral supply shares (opened here if new). */
export function liquidateIx(m: Market, p: {
  liquidator: PublicKey; position: PublicKey; liquidatorPosition: PublicKey;
  debtAsset: Asset; collateralAsset: Asset; liquidatorDebtToken: PublicKey; amount: bigint | number;
  pythSol?: PublicKey; pythUsdc?: PublicKey;
}): TransactionInstruction {
  const da = asset(p.debtAsset), ca = asset(p.collateralAsset);
  if (da === ca) throw new RangeError("debt and collateral asset must differ");
  return new TransactionInstruction({
    programId: m.programId,
    keys: [
      meta(p.liquidator, false, true), meta(m.market, true), meta(p.position, true), meta(p.liquidatorPosition, true),
      meta(mintOf(m, da)), meta(vaultOf(m, da), true), meta(p.liquidatorDebtToken, true), meta(tokenProgramOf(m)),
      meta(p.pythSol ?? SPONSORED_FEED[SOL]), meta(p.pythUsdc ?? SPONSORED_FEED[USDC]),
    ],
    data: Buffer.concat([Buffer.from([OP.Liquidate, da, ca]), u64(p.amount)]),
  });
}

// ---------------------------------------------------------------- account creation helpers

/** Create a 128-byte position account owned by the program. Sign with payer and the position keypair. */
export function createPositionIx(programId: PublicKey, payer: PublicKey, position: PublicKey, rentLamports: number): TransactionInstruction {
  return SystemProgram.createAccount({ fromPubkey: payer, newAccountPubkey: position, lamports: rentLamports, space: POSITION_SIZE, programId });
}

/** First deposit: create the position account and deposit in one transaction. */
export function openPositionAndDepositIxs(m: Market, p: {
  owner: PublicKey; payer?: PublicKey; position: Keypair; asset: Asset; userToken: PublicKey;
  amount: bigint | number; positionRent: number;
}): { instructions: TransactionInstruction[]; signers: Signer[] } {
  return {
    instructions: [
      createPositionIx(m.programId, p.payer ?? p.owner, p.position.publicKey, p.positionRent),
      depositIx(m, { owner: p.owner, position: p.position.publicKey, asset: p.asset, userToken: p.userToken, amount: p.amount }),
    ],
    signers: [p.position],
  };
}

/** Accounts for a new market: the market account and two empty vaults owned by the authority PDA. */
export function createMarketIxs(p: {
  programId: PublicKey; payer: PublicKey; market: Keypair; solVault: Keypair; usdcVault: Keypair;
  usdcMint: PublicKey; marketRent: number; tokenAccountRent: number; tokenProgram?: PublicKey;
}): { market: Market; instructions: TransactionInstruction[]; signers: Signer[] } {
  const tp = p.tokenProgram ?? TOKEN_PROGRAM_ID;
  const [authority, bump] = findAuthority(p.programId, p.market.publicKey);
  const m: Market = {
    programId: p.programId, market: p.market.publicKey, authority, bump,
    solVault: p.solVault.publicKey, usdcVault: p.usdcVault.publicKey, usdcMint: p.usdcMint, tokenProgram: tp,
  };
  const vault = (kp: Keypair, mint: PublicKey) => [
    SystemProgram.createAccount({ fromPubkey: p.payer, newAccountPubkey: kp.publicKey, lamports: p.tokenAccountRent, space: ACCOUNT_SIZE, programId: tp }),
    createInitializeAccount3Instruction(kp.publicKey, mint, authority, tp),
  ];
  return {
    market: m,
    instructions: [
      SystemProgram.createAccount({ fromPubkey: p.payer, newAccountPubkey: m.market, lamports: p.marketRent, space: MARKET_SIZE, programId: p.programId }),
      ...vault(p.solVault, WSOL_MINT), ...vault(p.usdcVault, p.usdcMint),
      initMarketIx(m),
    ],
    signers: [p.market, p.solVault, p.usdcVault],
  };
}

/** Move lamports into an existing wrapped SOL token account. */
export function wrapSolIxs(owner: PublicKey, wsolAccount: PublicKey, lamports: bigint | number): TransactionInstruction[] {
  return [
    SystemProgram.transfer({ fromPubkey: owner, toPubkey: wsolAccount, lamports: BigInt(lamports) }),
    createSyncNativeInstruction(wsolAccount),
  ];
}

// ---------------------------------------------------------------- account readers

export interface ReserveState { cash: bigint; borrows: bigint; protocolReserve: bigint; shares: bigint; borrowIndex: bigint }
export interface MarketState {
  bump: number; lastAccrual: bigint; authority: PublicKey; solVault: PublicKey; usdcVault: PublicKey;
  reserves: Record<Asset, ReserveState>;
}
export interface PositionState {
  owner: PublicKey; market: PublicKey; shares: Record<Asset, bigint>;
  debtPrincipal: Record<Asset, bigint>; debtIndex: Record<Asset, bigint>;
}

const view = (data: Uint8Array) => Buffer.from(data.buffer, data.byteOffset, data.byteLength);

export function decodeMarket(data: Uint8Array): MarketState {
  const b = view(data);
  if (b.length !== MARKET_SIZE || b.readBigUInt64LE(0) !== MARKET_MAGIC) throw new Error("not an initialized market account");
  const reserve = (o: number): ReserveState => ({
    cash: b.readBigUInt64LE(o), borrows: b.readBigUInt64LE(o + 8), protocolReserve: b.readBigUInt64LE(o + 16),
    shares: b.readBigUInt64LE(o + 24), borrowIndex: b.readBigUInt64LE(o + 32),
  });
  return {
    bump: b[8], lastAccrual: b.readBigUInt64LE(16),
    authority: new PublicKey(b.subarray(24, 56)), solVault: new PublicKey(b.subarray(56, 88)), usdcVault: new PublicKey(b.subarray(88, 120)),
    reserves: { 0: reserve(120), 1: reserve(168) },
  };
}

export function decodePosition(data: Uint8Array): PositionState {
  const b = view(data);
  if (b.length !== POSITION_SIZE || b.readBigUInt64LE(0) !== POSITION_MAGIC) throw new Error("not an open position account");
  return {
    owner: new PublicKey(b.subarray(8, 40)), market: new PublicKey(b.subarray(40, 72)),
    shares: { 0: b.readBigUInt64LE(72), 1: b.readBigUInt64LE(80) },
    debtPrincipal: { 0: b.readBigUInt64LE(88), 1: b.readBigUInt64LE(104) },
    debtIndex: { 0: b.readBigUInt64LE(96), 1: b.readBigUInt64LE(112) },
  };
}

/** Underlying amount of supply shares at the market's last accrual (rounded down, as on chain). */
export function sharesToAmount(r: ReserveState, shares: bigint): bigint {
  if (shares === 0n || r.shares === 0n) return 0n;
  const assets = r.cash + r.borrows - r.protocolReserve;
  return assets <= 0n ? 0n : (shares * assets) / r.shares;
}

/** Debt at the market's last accrual (rounded up, as on chain). */
export function currentDebt(r: ReserveState, principal: bigint, snapshot: bigint): bigint {
  if (principal === 0n) return 0n;
  if (snapshot === 0n || snapshot >= r.borrowIndex) return principal;
  return (principal * r.borrowIndex + snapshot - 1n) / snapshot;
}

// ---- interest accrual, a line-for-line copy of the program's accrueReserve / accrueAll (Program.lean)
const BPS_N = 10_000n, SECONDS_PER_YEAR_N = 31_536_000n, U64_LIMIT = 1n << 64n;
const mulDivDown64 = (a: bigint, b: bigint, d: bigint): bigint => {
  if (d === 0n) throw new Error("division by zero");
  const q = (a * b) / d;
  if (q >= U64_LIMIT) throw new Error("u64 overflow (the program would fail here)");
  return q;
};
/** Yearly borrow rate in bps for a utilization in bps (Params.borrowRateBps). */
export function borrowRateBps(utilBps: bigint): bigint {
  if (utilBps <= 8000n) return 100n + (utilBps * 900n) / 8000n;
  const u = utilBps > BPS_N ? BPS_N : utilBps;
  return 100n + 900n + ((u - 8000n) * 4000n) / (BPS_N - 8000n);
}
/** Supplier-owned value of a reserve: cash + borrows - reserve, floored at 0 (Program.totalAssets). */
export const totalAssets = (r: ReserveState): bigint => { const g = r.cash + r.borrows; return g >= r.protocolReserve ? g - r.protocolReserve : 0n; };
/** Utilization in bps, capped at 100% (Program.utilizationBps). */
export function utilizationBps(borrows: bigint, assets: bigint): bigint {
  if (assets === 0n || borrows === 0n) return 0n;
  if (borrows >= assets) return BPS_N;
  return mulDivDown64(borrows, BPS_N, assets);
}
/** Reserve state after accruing interest from lastTs to now, with the program's rounding. */
export function accrueReserve(r: ReserveState, lastTs: bigint, now: bigint): ReserveState {
  if (!(now > lastTs && r.borrows > 0n)) return { ...r };
  const util = utilizationBps(r.borrows, totalAssets(r));
  const rate = borrowRateBps(util);
  const dIdx = mulDivDown64(r.borrowIndex, rate * (now - lastTs), BPS_N * SECONDS_PER_YEAR_N);
  const newIdx = r.borrowIndex + dIdx;
  if (newIdx >= U64_LIMIT) throw new Error("u64 overflow (the program would fail here)");
  const newBor = mulDivDown64(r.borrows, newIdx, r.borrowIndex);
  const toReserve = mulDivDown64(newBor - r.borrows, 1000n, BPS_N);
  const newRes = r.protocolReserve + toReserve;
  if (newRes >= U64_LIMIT) throw new Error("u64 overflow (the program would fail here)");
  return { ...r, borrowIndex: newIdx, borrows: newBor, protocolReserve: newRes };
}
/** Market state as the next instruction at unix time now will see it, after accrueAll. Read-only view. */
export function accrueMarket(m: MarketState, now: bigint): MarketState {
  return {
    ...m,
    reserves: { 0: accrueReserve(m.reserves[0], m.lastAccrual, now), 1: accrueReserve(m.reserves[1], m.lastAccrual, now) },
    lastAccrual: now > m.lastAccrual ? now : m.lastAccrual,
  };
}

/** Find the open positions an owner holds in a market. */
export async function findPositions(conn: Connection, programId: PublicKey, owner: PublicKey, market: PublicKey): Promise<PublicKey[]> {
  const res = await conn.getProgramAccounts(programId, {
    filters: [{ dataSize: POSITION_SIZE }, { memcmp: { offset: 8, bytes: owner.toBase58() } }, { memcmp: { offset: 40, bytes: market.toBase58() } }],
    dataSlice: { offset: 0, length: 0 },
  });
  return res.map((r) => r.pubkey);
}

// ---------------------------------------------------------------- fresh Pyth prices

export const HERMES_ENDPOINT = "https://hermes.pyth.network";

/**
 * Latest signed update for both feeds from Hermes, base64, ready for withFreshPrices.
 * Hermes needs a Pyth API key on every request. Keep the key on a server (or use Pyth's
 * short-lived frontend tokens); do not ship it in site code.
 */
export async function fetchPriceUpdateData(opts: { apiKey: string; endpoint?: string; fetchFn?: typeof fetch }): Promise<string[]> {
  const url = new URL("/v2/updates/price/latest", opts.endpoint ?? HERMES_ENDPOINT);
  url.searchParams.append("ids[]", FEED_ID[SOL]);
  url.searchParams.append("ids[]", FEED_ID[USDC]);
  url.searchParams.set("encoding", "base64");
  url.searchParams.set("parsed", "false");
  const res = await (opts.fetchFn ?? fetch)(url, { headers: { Authorization: "Bearer " + opts.apiKey } });
  if (!res.ok) throw new Error("Hermes request failed: HTTP " + res.status);
  const body = (await res.json()) as { binary?: { data?: string[] } };
  const data = body.binary?.data;
  if (!data || data.length === 0) throw new Error("Hermes returned no update data");
  return data;
}

/** The part of PythTransactionBuilder this library uses (from @pythnetwork/pyth-solana-receiver). */
export interface PythBuilder {
  addPostPriceUpdates(priceUpdateData: string[]): Promise<void>;
  addPriceConsumerInstructions(
    f: (getPriceUpdateAccount: (feedId: string) => PublicKey) => Promise<{ instruction: TransactionInstruction; signers: Signer[]; computeUnits?: number }[]>,
  ): Promise<void>;
  buildVersionedTransactions(args: { computeUnitPriceMicroLamports?: number; tightComputeBudget?: boolean }): Promise<{ tx: VersionedTransaction; signers: Signer[] }[]>;
}

export interface FreshPrices { pythSol: PublicKey; pythUsdc: PublicKey }

/**
 * Post a Full-verified Pyth update for both feeds, then run the given instructions against the
 * freshly posted accounts. Get priceUpdateData from Hermes for FEED_ID[SOL] and FEED_ID[USDC]
 * (one update covers both). Full verification needs the VAA written and verified first, so the
 * builder returns more than one transaction; send them in order. The program instructions sit in
 * the last ones, together with the price posts when they fit, and the update accounts are closed
 * at the end when the builder was made with closeUpdateAccounts (the default).
 */
export async function withFreshPrices(
  builder: PythBuilder,
  priceUpdateData: string[],
  build: (prices: FreshPrices) => { instructions: TransactionInstruction[]; signers?: Signer[] },
  opts: { computeUnitPriceMicroLamports?: number; computeUnitsPerIx?: number } = {},
): Promise<{ tx: VersionedTransaction; signers: Signer[] }[]> {
  await builder.addPostPriceUpdates(priceUpdateData);
  await builder.addPriceConsumerInstructions(async (get) => {
    const out = build({ pythSol: get(FEED_ID[SOL]), pythUsdc: get(FEED_ID[USDC]) });
    const signers = out.signers ?? [];
    // Ephemeral signers (a new position keypair) go with the instruction that needs them.
    return out.instructions.map((instruction) => ({
      instruction,
      signers: signers.filter((s) => instruction.keys.some((k) => k.isSigner && k.pubkey.equals(s.publicKey))),
      computeUnits: opts.computeUnitsPerIx ?? 60_000,
    }));
  });
  return builder.buildVersionedTransactions({ computeUnitPriceMicroLamports: opts.computeUnitPriceMicroLamports ?? 0, tightComputeBudget: true });
}
