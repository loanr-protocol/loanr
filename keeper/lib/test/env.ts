// Shared LiteSVM setup for the local tests. Local only: no network, no real keys.
import fs from "node:fs";
import { LiteSVM, Clock, FailedTransactionMetadata } from "litesvm";
import { address, lamports, getTransactionDecoder, type Address } from "@solana/kit";
import { Keypair, PublicKey, Transaction, VersionedTransaction, LAMPORTS_PER_SOL, type TransactionInstruction, type Signer } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, ACCOUNT_SIZE, AccountLayout } from "@solana/spl-token";
import { FEED_ID, PYTH_RECEIVER, USDC_MINT, WSOL_MINT, type Asset } from "../src/index.ts";

export const SO_PATH = process.env.PROGRAM_SO ?? new URL("../../../build/loanr.so", import.meta.url);
export const START = 1_765_800_000n;
const PRICE_UPDATE_DISC = Buffer.from("22f123639d7ef4cd", "hex");

export function mintData(decimals: number): Buffer {
  const d = Buffer.alloc(82);
  d[44] = decimals;
  d[45] = 1;
  return d;
}

export function priceData(asset: Asset, price: bigint, conf: bigint, publish: bigint): Buffer {
  const d = Buffer.alloc(134);
  PRICE_UPDATE_DISC.copy(d, 0);
  d[40] = 1; // Full verification
  Buffer.from(FEED_ID[asset].slice(2), "hex").copy(d, 41);
  d.writeBigInt64LE(price, 73);
  d.writeBigUInt64LE(conf, 81);
  d.writeInt32LE(-8, 89);
  d.writeBigInt64LE(publish, 93);
  d.writeBigInt64LE(publish, 101);
  return d;
}

const a = (k: PublicKey): Address => address(k.toBase58());
const txDecoder = getTransactionDecoder();
const decodeTx = (bytes: Uint8Array) => txDecoder.decode(bytes);

export class Env {
  svm: LiteSVM;
  programId = Keypair.generate().publicKey;
  payer = Keypair.generate();
  usdcMint = USDC_MINT.mainnet; // mainnet build copy
  pyth: Record<Asset, PublicKey> = { 0: Keypair.generate().publicKey, 1: Keypair.generate().publicKey };

  constructor() {
    this.svm = new LiteSVM();
    this.svm.addProgram(a(this.programId), fs.readFileSync(SO_PATH));
    this.svm.airdrop(a(this.payer.publicKey), lamports(1000n * BigInt(LAMPORTS_PER_SOL)));
    this.setTime(START);
    this.put(WSOL_MINT, 1_461_600n, mintData(9), TOKEN_PROGRAM_ID);
    this.put(this.usdcMint, 1_461_600n, mintData(6), TOKEN_PROGRAM_ID);
  }

  put(addr: PublicKey, lam: bigint, data: Uint8Array, owner: PublicKey, executable = false) {
    this.svm.setAccount({ address: a(addr), lamports: lamports(lam), data, programAddress: a(owner), executable, space: BigInt(data.length) });
  }

  now(): bigint { return this.svm.getClock().unixTimestamp; }
  setTime(t: bigint) {
    const c = this.svm.getClock();
    this.svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, t));
  }
  warp(secs: bigint) { this.setTime(this.now() + secs); }
  rent(size: number): number { return Number(this.svm.minimumBalanceForRentExemption(BigInt(size))); }

  setPrice(asset: Asset, usd: number, confUsd = 0, age = 0n) {
    const p = BigInt(Math.round(usd * 1e8)), c = BigInt(Math.round(confUsd * 1e8));
    this.put(this.pyth[asset], 2_000_000n, priceData(asset, p, c, this.now() - age), PYTH_RECEIVER);
  }

  user(sol = 10): Keypair {
    const k = Keypair.generate();
    this.svm.airdrop(a(k.publicKey), lamports(BigInt(Math.round(sol * LAMPORTS_PER_SOL))));
    return k;
  }

  /** A token account with a balance (wrapped SOL is set up as a native account). */
  token(mint: PublicKey, owner: PublicKey, amount: bigint): PublicKey {
    const addr = Keypair.generate().publicKey;
    const native = mint.equals(WSOL_MINT);
    const rent = BigInt(this.rent(ACCOUNT_SIZE));
    const d = Buffer.alloc(ACCOUNT_SIZE);
    AccountLayout.encode({
      mint, owner, amount, delegateOption: 0, delegate: PublicKey.default, state: 1,
      isNativeOption: native ? 1 : 0, isNative: native ? rent : 0n, delegatedAmount: 0n,
      closeAuthorityOption: 0, closeAuthority: PublicKey.default,
    }, d);
    this.put(addr, rent + (native ? amount : 0n), d, TOKEN_PROGRAM_ID);
    return addr;
  }

  balance(acc: PublicKey): bigint {
    const x = this.svm.getAccount(a(acc));
    if (!x.exists) return 0n;
    return AccountLayout.decode(Buffer.from(x.data)).amount;
  }

  data(acc: PublicKey): Uint8Array {
    const x = this.svm.getAccount(a(acc));
    if (!x.exists) throw new Error("missing account " + acc.toBase58());
    return x.data;
  }

  /** Send one legacy transaction. Returns null on success, else the custom error code or error text. */
  send(ixs: TransactionInstruction[], signers: Signer[], feePayer: Keypair = this.payer): number | string | null {
    const tx = new Transaction();
    tx.add(...ixs);
    tx.feePayer = feePayer.publicKey;
    tx.recentBlockhash = this.svm.latestBlockhash();
    const all = [feePayer, ...signers.filter((s) => !s.publicKey.equals(feePayer.publicKey))];
    tx.sign(...all);
    return this.result(this.svm.sendTransaction(decodeTx(tx.serialize())));
  }

  sendVersioned(tx: VersionedTransaction): number | string | null {
    return this.result(this.svm.sendTransaction(decodeTx(tx.serialize())));
  }

  private result(r: unknown): number | string | null {
    this.svm.expireBlockhash();
    if (!(r instanceof FailedTransactionMetadata)) return null;
    const e: unknown = r.err();
    if (typeof e === "object" && e !== null && "err" in e && typeof e.err === "function") {
      const inner: unknown = e.err();
      if (typeof inner === "object" && inner !== null && "code" in inner && typeof inner.code === "number") return inner.code;
      return "InstructionError:" + String(inner);
    }
    return String(e) + "\n" + r.meta().logs().join("\n");
  }
}
