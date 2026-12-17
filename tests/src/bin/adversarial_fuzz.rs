//! Stateful and adversarial fuzzer for the loanr lending program (local LiteSVM only).
//!
//! Runs N deterministic, seeded sequences of random multi-user steps against
//! build/loanr.so: deposits, withdraws, borrows, repays, liquidations, time
//! warps, price shocks, stale / wide-confidence / malformed Pyth feeds,
//! malformed instruction bytes, missing signatures, unauthorized signers and
//! account spoofing (wrong vault, mint, authority, price account, foreign
//! token account, foreign position).
//!
//! After every step it checks invariants read straight from account bytes:
//!   I1  tracked cash == SPL vault token balance, for both assets
//!   I2  a failed step changes no market, position, vault or user token account
//!   I3  supplier claims (sum of shares valued at the share price) fit in
//!       supplier assets (cash + borrows - protocol reserve)
//!   I4  sum of position shares == reserve total shares, for both assets
//!   I5  supplier assets <= deposit cap, for both assets
//!   I6  no vault pays out unless the step is a withdraw/borrow signed by the
//!       position owner (withdraw) or by the borrower (borrow)
//!   I7  the sum of both vault balances and all user token balances is constant
//!   I8  every adversarial step is rejected
//!
//! Usage: cargo run --release --bin adversarial_fuzz [-- SEQUENCES STEPS_PER_SEQUENCE]
//! Defaults: 3000 sequences x 40 steps. Exit code 1 on any invariant failure.

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::{address, Address};
use solana_clock::Clock;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::collections::BTreeMap;
use std::time::Instant;

const TOKEN_PROGRAM: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const PYTH_RECEIVER: Address = address!("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const WSOL_MINT: Address = address!("So11111111111111111111111111111111111111112");
const USDC_MINT: Address = address!("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
const FEED_SOL: &str = "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";
const FEED_USDC: &str = "eaa020c61cc479712813461ce153894a96a6c00b21ed0cfc2798d1f9a9e9c94a";
const PRICE_UPDATE_DISC: [u8; 8] = [34, 241, 35, 99, 157, 126, 244, 205];

const SOL: u64 = 1_000_000_000;
const USDC: u64 = 1_000_000;
const RENT_TOKEN: u64 = 2_039_280;
const START_TS: i64 = 1_800_000_000;
const ALL: u64 = u64::MAX;
const CAP: [u64; 2] = [10_000 * SOL, 1_000_000 * USDC];
const USERS: usize = 4;
const WALLET: [u64; 2] = [2_000_000 * SOL, 200_000_000 * USDC];

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng { Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03 | 1) }
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn range(&mut self, lo: u64, hi: u64) -> u64 { lo + self.below(hi - lo + 1) }
    fn amount(&mut self, unit: u64, max_units: u64) -> u64 {
        match self.below(12) {
            0 => 0,
            1 => 1,
            2 => ALL,
            3 => self.range(1, unit),
            4 => unit * self.range(max_units, max_units * 3),
            _ => {
                let mag = 10u64.pow(self.below(5) as u32);
                (self.range(1, max_units) * unit / mag).max(1)
            }
        }
    }
}

fn hex32(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 { out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap(); }
    out
}
fn mint_data(decimals: u8) -> Vec<u8> { let mut d = vec![0u8; 82]; d[44] = decimals; d[45] = 1; d }
fn token_data(mint: &Address, owner: &Address, amount: u64, native: bool) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    if native { d[109..113].copy_from_slice(&1u32.to_le_bytes()); d[113..121].copy_from_slice(&RENT_TOKEN.to_le_bytes()); }
    d
}
fn price_data(feed: &str, price: i64, conf: u64, publish: i64) -> Vec<u8> {
    let mut d = vec![0u8; 134];
    d[0..8].copy_from_slice(&PRICE_UPDATE_DISC);
    d[40] = 1;
    d[41..73].copy_from_slice(&hex32(feed));
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[81..89].copy_from_slice(&conf.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&publish.to_le_bytes());
    d[101..109].copy_from_slice(&publish.to_le_bytes());
    d
}

struct User { kp: Keypair, pos: Address, lpos: Address, tok: [Address; 2], alt: [Address; 2] }

struct Env {
    svm: LiteSVM,
    program: Address,
    payer: Keypair,
    market: Address,
    auth: Address,
    bump: u8,
    vault: [Address; 2],
    pyth: [Address; 2],
    users: Vec<User>,
}

impl Env {
    fn new() -> Env {
        let so = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../build/loanr.so")).expect("build the program first");
        let mut svm = LiteSVM::new();
        let program = Address::new_unique();
        svm.add_program(program, &so).expect("load loanr.so");
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100 * SOL).unwrap();
        let mut clk = svm.get_sysvar::<Clock>();
        clk.unix_timestamp = START_TS;
        clk.slot = 1_000;
        svm.set_sysvar::<Clock>(&clk);
        svm.set_account(WSOL_MINT, Account { lamports: 1_461_600, data: mint_data(9), owner: TOKEN_PROGRAM, ..Default::default() }).unwrap();
        svm.set_account(USDC_MINT, Account { lamports: 1_461_600, data: mint_data(6), owner: TOKEN_PROGRAM, ..Default::default() }).unwrap();
        let market = Address::new_unique();
        svm.set_account(market, Account { lamports: 10_000_000, data: vec![0u8; 216], owner: program, ..Default::default() }).unwrap();
        let (auth, bump) = Address::find_program_address(&[b"auth", market.as_ref()], &program);
        let vault = [Address::new_unique(), Address::new_unique()];
        let pyth = [Address::new_unique(), Address::new_unique()];
                let mut e = Env { svm, program, payer, market, auth, bump, vault, pyth, users: vec![] };
        e.put_token(vault[0], WSOL_MINT, auth, 0);
        e.put_token(vault[1], USDC_MINT, auth, 0);
        e.set_price(0, 150_00000000, 0, START_TS);
        e.set_price(1, 1_00000000, 0, START_TS);
        let payer = e.payer.insecure_clone();
        let ix = e.ix_init();
        e.send(&[&payer], ix, true).expect("init");
        for _ in 0..USERS {
            let kp = Keypair::new();
            e.svm.airdrop(&kp.pubkey(), 10 * SOL).unwrap();
            let pos = e.new_position();
            let lpos = e.new_position();
            let tok = [e.new_token(WSOL_MINT, kp.pubkey(), WALLET[0]), e.new_token(USDC_MINT, kp.pubkey(), WALLET[1])];
            // extra token accounts owned by the vault authority's key? no: owned by another user, used for spoofing
            let alt = [e.new_token(WSOL_MINT, kp.pubkey(), 0), e.new_token(USDC_MINT, kp.pubkey(), 0)];
            e.users.push(User { kp, pos, lpos, tok, alt });
        }
        e
    }
    fn put_token(&mut self, addr: Address, mint: Address, owner: Address, amount: u64) {
        let native = mint == WSOL_MINT;
        let lamports = if native { RENT_TOKEN + amount } else { RENT_TOKEN };
        self.svm.set_account(addr, Account { lamports, data: token_data(&mint, &owner, amount, native), owner: TOKEN_PROGRAM, ..Default::default() }).unwrap();
    }
    fn new_token(&mut self, mint: Address, owner: Address, amount: u64) -> Address { let a = Address::new_unique(); self.put_token(a, mint, owner, amount); a }
    fn new_position(&mut self) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: 10_000_000, data: vec![0u8; 128], owner: self.program, ..Default::default() }).unwrap();
        a
    }
    fn set_raw_price(&mut self, asset: usize, owner: Address, data: Vec<u8>) {
        self.svm.set_account(self.pyth[asset], Account { lamports: 2_000_000, data, owner, ..Default::default() }).unwrap();
    }
    fn set_price(&mut self, asset: usize, price: i64, conf: u64, publish: i64) {
        let feed = if asset == 0 { FEED_SOL } else { FEED_USDC };
        self.set_raw_price(asset, PYTH_RECEIVER, price_data(feed, price, conf, publish));
    }
    fn price(&self, asset: usize) -> i64 {
        let d = self.svm.get_account(&self.pyth[asset]).unwrap().data;
        if d.len() < 81 { 0 } else { i64::from_le_bytes(d[73..81].try_into().unwrap()) }
    }
    fn now(&self) -> i64 { self.svm.get_sysvar::<Clock>().unix_timestamp }
    fn warp(&mut self, secs: i64) {
        let mut clk = self.svm.get_sysvar::<Clock>();
        clk.unix_timestamp += secs;
        clk.slot += (secs as u64) * 2 + 1;
        self.svm.set_sysvar::<Clock>(&clk);
        self.svm.expire_blockhash();
    }
    fn send(&mut self, signers: &[&Keypair], ix: Instruction, payer_signs: bool) -> Result<(), String> {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let fee_payer = if payer_signs { self.payer.pubkey() } else { signers[0].pubkey() };
        let msg = Message::new(&[ix], Some(&fee_payer));
        let mut all: Vec<&Keypair> = vec![];
        if payer_signs { all.push(&self.payer); }
        let required: Vec<Address> = msg.account_keys[..msg.header.num_required_signatures as usize].to_vec();
        for s in signers { if required.contains(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) { all.push(s); } }
        let tx = Transaction::new(&all, msg, bh);
        match self.svm.send_transaction(tx) {
            Ok(_) => Ok(()),
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }
    fn ix_init(&self) -> Instruction {
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(self.market, false),
                AccountMeta::new_readonly(self.auth, false),
                AccountMeta::new(self.vault[0], false),
                AccountMeta::new(self.vault[1], false),
                AccountMeta::new_readonly(WSOL_MINT, false),
                AccountMeta::new_readonly(USDC_MINT, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM, false),
            ],
            data: vec![0, self.bump],
        }
    }
    fn mint(a: usize) -> Address { if a == 0 { WSOL_MINT } else { USDC_MINT } }

    // ---- raw reads ----
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).map(|x| x.data).unwrap_or_default() }
    fn u64_at(&self, a: &Address, off: usize) -> u64 {
        let d = self.data(a);
        if d.len() < off + 8 { 0 } else { u64::from_le_bytes(d[off..off + 8].try_into().unwrap()) }
    }
    fn res(&self, a: usize, f: usize) -> u64 { self.u64_at(&self.market, 120 + 48 * a + f) }
    fn bal(&self, t: &Address) -> u64 { self.u64_at(t, 64) }
    fn pos_owner(&self, p: &Address) -> Vec<u8> { let d = self.data(p); if d.len() < 40 || d[..8] == [0u8; 8] { vec![] } else { d[8..40].to_vec() } }
    fn positions(&self) -> Vec<Address> { self.users.iter().flat_map(|u| [u.pos, u.lpos]).collect() }

    fn snapshot(&self) -> Vec<(Address, Vec<u8>)> {
        let mut v = vec![self.market, self.vault[0], self.vault[1]];
        for u in &self.users { v.extend([u.pos, u.lpos, u.tok[0], u.tok[1], u.alt[0], u.alt[1]]); }
        v.into_iter().map(|a| (a, self.data(&a))).collect()
    }
    fn token_total(&self) -> [u128; 2] {
        let mut t = [self.bal(&self.vault[0]) as u128, self.bal(&self.vault[1]) as u128];
        for u in &self.users { for a in 0..2 { t[a] += self.bal(&u.tok[a]) as u128 + self.bal(&u.alt[a]) as u128; } }
        t
    }
}

#[derive(Default)]
struct Stats {
    steps: u64,
    ok: u64,
    rejected: u64,
    adversarial: u64,
    adversarial_rejected: u64,
    liquidations: u64,
    by_kind: BTreeMap<&'static str, (u64, u64)>, // (sent, succeeded)
    failures: Vec<String>,
}

fn check_invariants(e: &Env, s: &mut Stats, ctx: &str) {
    for a in 0..2 {
        let cash = e.res(a, 0);
        let vb = e.bal(&e.vault[a]);
        if cash != vb { s.failures.push(format!("{ctx}: I1 cash {cash} != vault {vb} (asset {a})")); }
        let borrows = e.res(a, 8);
        let reserve = e.res(a, 16);
        let shares = e.res(a, 24);
        let assets = (cash as u128 + borrows as u128).saturating_sub(reserve as u128);
        if assets > CAP[a] as u128 { s.failures.push(format!("{ctx}: I5 assets {assets} > cap {} (asset {a})", CAP[a])); }
        let mut sum_shares = 0u128;
        let mut claims = 0u128;
        for p in e.positions() {
            let ps = e.u64_at(&p, 72 + 8 * a) as u128;
            sum_shares += ps;
            if ps > 0 && shares > 0 { claims += ps * assets / shares as u128; }
        }
        if sum_shares != shares as u128 { s.failures.push(format!("{ctx}: I4 share sum {sum_shares} != total {shares} (asset {a})")); }
        if claims > assets { s.failures.push(format!("{ctx}: I3 claims {claims} > assets {assets} (asset {a})")); }
    }
}

fn run_sequence(seq: u64, steps: usize, s: &mut Stats) {
    let mut rng = Rng::new(seq);
    let mut e = Env::new();
    let total0 = e.token_total();
    check_invariants(&e, s, &format!("seq {seq} init"));
    // setup: every user supplies one asset as collateral so borrows and liquidations can happen
    for i in 0..USERS {
        let k = e.users[i].kp.insecure_clone();
        let a = i % 2;
        let (p, t) = (e.users[i].pos, e.users[i].tok[a]);
        let amt = if a == 0 { rng.range(50, 400) * SOL } else { rng.range(5_000, 40_000) * USDC };
        let mut d = vec![1u8, a as u8]; d.extend_from_slice(&amt.to_le_bytes());
        let ix = Instruction { program_id: e.program, accounts: vec![AccountMeta::new_readonly(k.pubkey(), true), AccountMeta::new(e.market, false), AccountMeta::new(p, false), AccountMeta::new_readonly(Env::mint(a), false), AccountMeta::new(e.vault[a], false), AccountMeta::new(t, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false)], data: d };
        let _ = e.send(&[&k], ix, true);
    }
    for i in 0..USERS {
        let k = e.users[i].kp.insecure_clone();
        let a = 1 - (i % 2);
        let (p, t) = (e.users[i].pos, e.users[i].tok[a]);
        let amt = if a == 0 { rng.range(5, 40) * SOL } else { rng.range(2_000, 30_000) * USDC };
        let mut d = vec![3u8, a as u8]; d.extend_from_slice(&amt.to_le_bytes());
        let ix = Instruction { program_id: e.program, accounts: vec![AccountMeta::new_readonly(k.pubkey(), true), AccountMeta::new(e.market, false), AccountMeta::new(p, false), AccountMeta::new_readonly(e.auth, false), AccountMeta::new_readonly(Env::mint(a), false), AccountMeta::new(e.vault[a], false), AccountMeta::new(t, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false), AccountMeta::new_readonly(e.pyth[0], false), AccountMeta::new_readonly(e.pyth[1], false)], data: d };
        let _ = e.send(&[&k], ix, true);
    }
    check_invariants(&e, s, &format!("seq {seq} setup"));
    for step in 0..steps {
        let ctx = format!("seq {seq} step {step}");
        let before = e.snapshot();
        let vault_before = [e.bal(&e.vault[0]), e.bal(&e.vault[1])];
        let u = rng.below(USERS as u64) as usize;
        let v = (u + 1 + rng.below(USERS as u64 - 1) as usize) % USERS;
        let a = rng.below(2) as usize;
        let unit = [SOL, USDC][a];
        let maxu = [2_000, 200_000][a];
        let roll = rng.below(100);
        let uk = e.users[u].kp.insecure_clone();
        let vk = e.users[v].kp.insecure_clone();
        let mut fresh_open = false;
        let (kind, adversarial, res, payout_allowed): (&'static str, bool, Result<(), String>, [bool; 2]);

        if roll < 62 {
            // honest random operations by user u
            let pos = e.users[u].pos;
            let a = if rng.below(3) != 0 { 1 - (u % 2) } else { a };
            let maxu = [2_000, 200_000][a];
            let unit = [SOL, USDC][a];
            let amt = rng.amount(unit, maxu);
            let tok = e.users[u].tok[a];
            let simple = |e: &Env, op: u8, signer: &Address, pos: &Address, tok: &Address, amt: u64| {
                let mut data = vec![op, a as u8];
                data.extend_from_slice(&amt.to_le_bytes());
                Instruction { program_id: e.program, accounts: vec![
                    AccountMeta::new_readonly(*signer, true), AccountMeta::new(e.market, false), AccountMeta::new(*pos, false),
                    AccountMeta::new_readonly(Env::mint(a), false), AccountMeta::new(e.vault[a], false), AccountMeta::new(*tok, false),
                    AccountMeta::new_readonly(TOKEN_PROGRAM, false)], data }
            };
            let priced = |e: &Env, op: u8, signer: &Address, pos: &Address, tok: &Address, amt: u64| {
                let mut data = vec![op, a as u8];
                data.extend_from_slice(&amt.to_le_bytes());
                Instruction { program_id: e.program, accounts: vec![
                    AccountMeta::new_readonly(*signer, true), AccountMeta::new(e.market, false), AccountMeta::new(*pos, false),
                    AccountMeta::new_readonly(e.auth, false), AccountMeta::new_readonly(Env::mint(a), false), AccountMeta::new(e.vault[a], false),
                    AccountMeta::new(*tok, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                    AccountMeta::new_readonly(e.pyth[0], false), AccountMeta::new_readonly(e.pyth[1], false)], data }
            };
            match roll {
                0..=14 => { kind = "deposit"; let ix = simple(&e, 1, &uk.pubkey(), &pos, &tok, amt); res = e.send(&[&uk], ix, true); payout_allowed = [false; 2]; }
                15..=25 => { kind = "withdraw"; let ix = priced(&e, 2, &uk.pubkey(), &pos, &tok, amt); res = e.send(&[&uk], ix, true); let mut p = [false; 2]; p[a] = true; payout_allowed = p; }
                26..=38 => { kind = "borrow"; let amt = if rng.below(2) == 0 { if a == 0 { rng.range(1, 300) * SOL } else { rng.range(100, 60_000) * USDC } } else { amt }; let ix = priced(&e, 3, &uk.pubkey(), &pos, &tok, amt); res = e.send(&[&uk], ix, true); let mut p = [false; 2]; p[a] = true; payout_allowed = p; }
                39..=47 => {
                    kind = "repay";
                    let target = if rng.below(3) == 0 { e.users[v].pos } else { pos };
                    let ix = simple(&e, 4, &uk.pubkey(), &target, &tok, amt);
                    res = e.send(&[&uk], ix, true); payout_allowed = [false; 2];
                }
                48..=56 => {
                    kind = "liquidate";
                    let target0 = (0..USERS).map(|k| (k + v) % USERS).find(|&k| e.u64_at(&e.users[k].pos, 88) > 0 || e.u64_at(&e.users[k].pos, 104) > 0);
                    let da = match target0 { Some(t) if rng.below(4) != 0 => if e.u64_at(&e.users[t].pos, 88) > 0 { 0 } else { 1 }, _ => a };
                    let ca = if rng.below(8) == 0 { da } else { 1 - da };
                    if rng.below(3) != 0 {
                        // crash the collateral asset's price (or raise the debt asset's price) with a fresh timestamp
                        let now = e.now();
                        let crash = ca;
                        let p = e.price(crash);
                        let p = if p > 0 { p } else if crash == 0 { 150_00000000 } else { 1_00000000 };
                        e.set_price(crash, (p * rng.range(40, 90) as i64 / 100).max(1), 0, now);
                        let q = e.price(1 - crash);
                        e.set_price(1 - crash, if q > 0 { q } else if crash == 0 { 1_00000000 } else { 150_00000000 }, 0, now);
                    }
                    let target = if rng.below(4) == 0 { v } else { (0..USERS).map(|k| (k + v) % USERS).find(|&k| e.u64_at(&e.users[k].pos, 88) > 0 || e.u64_at(&e.users[k].pos, 104) > 0).unwrap_or(v) };
                    let debt = e.u64_at(&e.users[target].pos, 88 + 16 * da);
                    let amt = if debt > 0 && rng.below(4) != 0 { (debt / 2).max(1) } else { amt };
                    if rng.below(2) == 0 { let now = e.now(); for x in 0..2 { let p = e.price(x); let base = if x == 0 { 150_00000000 } else { 1_00000000 }; e.set_price(x, if p > 0 && rng.below(3) != 0 { p } else { base }, 0, now); } }
                    let mut data = vec![5, da as u8, ca as u8];
                    data.extend_from_slice(&amt.to_le_bytes());
                    let ix = Instruction { program_id: e.program, accounts: vec![
                        AccountMeta::new_readonly(uk.pubkey(), true), AccountMeta::new(e.market, false), AccountMeta::new(e.users[target].pos, false),
                        AccountMeta::new(e.users[u].lpos, false), AccountMeta::new_readonly(Env::mint(da), false), AccountMeta::new(e.vault[da], false),
                        AccountMeta::new(e.users[u].tok[da], false), AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                        AccountMeta::new_readonly(e.pyth[0], false), AccountMeta::new_readonly(e.pyth[1], false)], data };
                    res = e.send(&[&uk], ix, true); payout_allowed = [false; 2];
                }
                _ => {
                    kind = "warp";
                    let secs = match rng.below(4) { 0 => rng.range(1, 60), 1 => rng.range(60, 86_400), 2 => rng.range(86_400, 30 * 86_400), _ => rng.range(30 * 86_400, 365 * 86_400) } as i64;
                    e.warp(secs);
                    let now = e.now();
                    for x in 0..2 { let p = e.price(x); if p > 0 { e.set_price(x, p, 0, now); } }
                    res = Ok(()); payout_allowed = [false; 2];
                }
            }
            adversarial = false;
        } else if roll < 72 {
            // price environment changes: shocks, stale, wide confidence, malformed feeds
            adversarial = false;
            res = Ok(()); payout_allowed = [false; 2];
            let now = e.now();
            let x = rng.below(2) as usize;
            let cur = e.price(x).max(1);
            match rng.below(8) {
                0 => { kind = "price shock"; let pct = rng.range(20, 300) as i64; e.set_price(x, (cur * pct / 100).max(1), 0, now); }
                1 => { kind = "stale price"; e.set_price(x, cur, 0, now - rng.range(61, 100_000) as i64); }
                2 => { kind = "future price"; e.set_price(x, cur, 0, now + rng.range(61, 100_000) as i64); }
                3 => { kind = "wide confidence"; e.set_price(x, cur, (cur as u64) * rng.range(3, 50) / 100, now); }
                4 => { kind = "zero/negative price"; e.set_price(x, if rng.below(2) == 0 { 0 } else { -cur }, 0, now); }
                5 => { kind = "wrong feed id"; let other = if x == 0 { FEED_USDC } else { FEED_SOL }; e.set_raw_price(x, PYTH_RECEIVER, price_data(other, cur, 0, now)); }
                6 => { kind = "price not owned by Pyth"; e.set_raw_price(x, e.program, price_data(if x == 0 { FEED_SOL } else { FEED_USDC }, cur, 0, now)); }
                _ => { kind = "truncated/partial price"; let mut d = price_data(if x == 0 { FEED_SOL } else { FEED_USDC }, cur, 0, now); if rng.below(2) == 0 { d.truncate(rng.below(133) as usize); } else { d[40] = 0; } e.set_raw_price(x, PYTH_RECEIVER, d); }
            }
        } else {
            // adversarial steps: every one must be rejected
            adversarial = true;
            payout_allowed = [false; 2];
            let amt = rng.amount(unit, maxu / 4);
            let amt = if amt == 0 || amt == ALL { unit } else { amt };
            let upos = e.users[u].pos;
            let vpos = e.users[v].pos;
            let utok = e.users[u].tok[a];
            let vtok = e.users[v].tok[a];
            let mk = |e: &Env, data: Vec<u8>, accts: Vec<AccountMeta>| Instruction { program_id: e.program, accounts: accts, data };
            let d10 = |op: u8, asset: u8, amt: u64| { let mut d = vec![op, asset]; d.extend_from_slice(&amt.to_le_bytes()); d };
            let simple_accts = |e: &Env, signer: Address, signed: bool, pos: Address, mint: Address, vault: Address, tok: Address| vec![
                AccountMeta::new_readonly(signer, signed), AccountMeta::new(e.market, false), AccountMeta::new(pos, false),
                AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false), AccountMeta::new(tok, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false)];
            let priced_accts = |e: &Env, signer: Address, signed: bool, pos: Address, auth: Address, mint: Address, vault: Address, tok: Address, p0: Address, p1: Address| vec![
                AccountMeta::new_readonly(signer, signed), AccountMeta::new(e.market, false), AccountMeta::new(pos, false), AccountMeta::new_readonly(auth, false),
                AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false), AccountMeta::new(tok, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                AccountMeta::new_readonly(p0, false), AccountMeta::new_readonly(p1, false)];
            match rng.below(14) {
                0 => { // attacker withdraws the victim's shares into the attacker's token account
                    kind = if e.pos_owner(&vpos) == uk.pubkey().as_ref().to_vec() { "withdraw (position opened earlier by this signer)" } else { "adv: withdraw victim position" };
                    let ix = mk(&e, d10(2, a as u8, ALL), priced_accts(&e, uk.pubkey(), true, vpos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1]));
                    res = e.send(&[&uk], ix, true);
                }
                1 => { // attacker borrows against the victim's collateral
                    kind = if e.pos_owner(&vpos) == uk.pubkey().as_ref().to_vec() { "borrow (position opened earlier by this signer)" } else { "adv: borrow on victim position" };
                    let ix = mk(&e, d10(3, a as u8, amt), priced_accts(&e, uk.pubkey(), true, vpos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1]));
                    res = e.send(&[&uk], ix, true);
                }
                2 => { // victim named as signer but does not sign; attacker pays and signs
                    kind = "adv: missing owner signature";
                    let op = if rng.below(2) == 0 { 2 } else { 3 };
                    let ix = mk(&e, d10(op, a as u8, ALL), priced_accts(&e, vk.pubkey(), false, vpos, e.auth, Env::mint(a), e.vault[a], vtok, e.pyth[0], e.pyth[1]));
                    res = e.send(&[&uk], ix, true);
                }
                3 => { // withdraw payout sent to another user's token account
                    kind = "withdraw to another user's token account (owner signs)";
                    let ix = mk(&e, d10(2, a as u8, ALL), priced_accts(&e, vk.pubkey(), true, vpos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1]));
                    res = e.send(&[&vk], ix, true);
                }
                4 => { // spoofed vault: a user token account passed as the vault
                    kind = "adv: spoofed vault";
                    let op = 1 + rng.below(4) as u8;
                    let fake = e.users[u].alt[a];
                    let ix = if op == 1 || op == 4 { mk(&e, d10(op, a as u8, amt), simple_accts(&e, uk.pubkey(), true, upos, Env::mint(a), fake, utok)) }
                             else { mk(&e, d10(op, a as u8, amt), priced_accts(&e, uk.pubkey(), true, upos, e.auth, Env::mint(a), fake, utok, e.pyth[0], e.pyth[1])) };
                    res = e.send(&[&uk], ix, true);
                }
                5 => { // wrong mint for the asset byte
                    kind = "adv: wrong mint";
                    let op = 1 + rng.below(4) as u8;
                    let m = Env::mint(1 - a);
                    let ix = if op == 1 || op == 4 { mk(&e, d10(op, a as u8, amt), simple_accts(&e, uk.pubkey(), true, upos, m, e.vault[a], utok)) }
                             else { mk(&e, d10(op, a as u8, amt), priced_accts(&e, uk.pubkey(), true, upos, e.auth, m, e.vault[a], utok, e.pyth[0], e.pyth[1])) };
                    res = e.send(&[&uk], ix, true);
                }
                6 => { // spoofed vault authority on withdraw/borrow
                    kind = "adv: spoofed authority";
                    let op = if rng.below(2) == 0 { 2 } else { 3 };
                    let ix = mk(&e, d10(op, a as u8, ALL), priced_accts(&e, uk.pubkey(), true, upos, uk.pubkey(), Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1]));
                    res = e.send(&[&uk], ix, true);
                }
                7 => { // swapped or substituted price accounts
                    kind = "swapped price account order (owner signs)";
                    let op = if rng.below(2) == 0 { 2 } else { 3 };
                    let ix = mk(&e, d10(op, a as u8, amt.max(1)), priced_accts(&e, uk.pubkey(), true, upos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[1], e.pyth[0]));
                    res = e.send(&[&uk], ix, true);
                }
                8 => { // malformed instruction bytes
                    kind = "adv: malformed instruction data";
                    let data: Vec<u8> = match rng.below(6) {
                        0 => vec![],
                        1 => vec![rng.range(6, 255) as u8],
                        2 => { let mut d = d10(1 + rng.below(4) as u8, a as u8, amt); d.truncate(rng.range(1, 9) as usize); d }
                        3 => d10(1 + rng.below(5) as u8, rng.range(2, 255) as u8, amt),
                        4 => d10(1 + rng.below(4) as u8, a as u8, 0),
                        _ => vec![5, rng.range(2, 255) as u8, a as u8, 1, 0, 0, 0, 0, 0, 0, 0],
                    };
                    let op = data.first().copied().unwrap_or(0);
                    let ix = if op == 2 || op == 3 || op == 5 { mk(&e, data, priced_accts(&e, uk.pubkey(), true, upos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1])) }
                             else { mk(&e, data, simple_accts(&e, uk.pubkey(), true, upos, Env::mint(a), e.vault[a], utok)) };
                    res = e.send(&[&uk], ix, true);
                }
                9 => { // too few accounts
                    kind = "adv: missing accounts";
                    let op = 1 + rng.below(5) as u8;
                    let mut accts = if op == 2 || op == 3 || op == 5 { priced_accts(&e, uk.pubkey(), true, upos, e.auth, Env::mint(a), e.vault[a], utok, e.pyth[0], e.pyth[1]) }
                                    else { simple_accts(&e, uk.pubkey(), true, upos, Env::mint(a), e.vault[a], utok) };
                    let keep = rng.below(accts.len() as u64 - 1) as usize + 1;
                    accts.truncate(keep);
                    let ix = mk(&e, d10(op, a as u8, amt), accts);
                    res = e.send(&[&uk], ix, true);
                }
                10 => { // re-run InitMarket on the live market
                    kind = "adv: init market twice";
                    let ix = e.ix_init();
                    res = e.send(&[&uk], ix, true);
                }
                11 => { // liquidation with the same debt and collateral asset, or the target's own position as liquidator position
                    kind = "adv: liquidation misuse";
                    let mut data = vec![5, a as u8, a as u8];
                    data.extend_from_slice(&amt.to_le_bytes());
                    let lpos = if rng.below(2) == 0 { e.users[u].lpos } else { vpos };
                    let ix = mk(&e, data, vec![
                        AccountMeta::new_readonly(uk.pubkey(), true), AccountMeta::new(e.market, false), AccountMeta::new(vpos, false),
                        AccountMeta::new(lpos, false), AccountMeta::new_readonly(Env::mint(a), false), AccountMeta::new(e.vault[a], false),
                        AccountMeta::new(utok, false), AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                        AccountMeta::new_readonly(e.pyth[0], false), AccountMeta::new_readonly(e.pyth[1], false)]);
                    res = e.send(&[&uk], ix, true);
                }
                12 => { // attacker deposits into the victim's position (position owner check)
                    let vopen = e.u64_at(&vpos, 0) != 0;
                    let mine = e.pos_owner(&vpos) == uk.pubkey().as_ref().to_vec();
                    kind = if !vopen { "deposit (opens a fresh position)" } else if mine { "deposit (position opened earlier by this signer)" } else { "adv: deposit into victim position" };
                    fresh_open = !vopen;
                    let ix = mk(&e, d10(1, a as u8, amt), simple_accts(&e, uk.pubkey(), true, vpos, Env::mint(a), e.vault[a], utok));
                    res = e.send(&[&uk], ix, true);
                }
                _ => { // deposit paid from another user's token account
                    kind = "adv: deposit from foreign token account";
                    let ix = mk(&e, d10(1, a as u8, amt), simple_accts(&e, uk.pubkey(), true, upos, Env::mint(a), e.vault[a], vtok));
                    res = e.send(&[&uk], ix, true);
                }
            }
        }

        let adversarial = adversarial && !kind.contains("owner signs)");
        let payout_allowed = if kind.contains("owner signs)") || (kind.contains("this signer)") && !kind.starts_with("deposit (position")) { [true; 2] } else { payout_allowed };
        s.steps += 1;
        let entry = s.by_kind.entry(kind).or_insert((0, 0));
        entry.0 += 1;
        let env_change = ["warp", "price", "stale", "future", "wide", "zero", "wrong feed", "truncated"].iter().any(|p| kind.starts_with(p));
        let succeeded = res.is_ok() && !env_change;
        if succeeded { entry.1 += 1; }
        let adversarial = adversarial && !fresh_open && !kind.contains("this signer)");
        if adversarial {
            s.adversarial += 1;
            if res.is_err() { s.adversarial_rejected += 1; } else { s.failures.push(format!("{ctx}: I8 adversarial step succeeded: {kind}")); }
        } else if res.is_ok() { s.ok += 1; } else { s.rejected += 1; }
        if kind == "liquidate" && res.is_ok() { s.liquidations += 1; }

        if res.is_err() {
            let after = e.snapshot();
            if after != before { s.failures.push(format!("{ctx}: I2 failed step changed state: {kind}")); }
        }
        for x in 0..2 {
            let vb = e.bal(&e.vault[x]);
            if vb < vault_before[x] && !payout_allowed[x] {
                s.failures.push(format!("{ctx}: I6 vault {x} paid out {} on step {kind} (ok={})", vault_before[x] - vb, res.is_ok()));
            }
        }
        if e.token_total() != total0 { s.failures.push(format!("{ctx}: I7 token conservation broken after {kind}")); }
        check_invariants(&e, s, &format!("{ctx} after {kind}"));
        if s.failures.len() > 20 { return; }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let seqs: u64 = args.get(1).and_then(|v| v.parse().ok()).unwrap_or(3000);
    let steps: usize = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(40);
    let t0 = Instant::now();
    let mut s = Stats::default();
    let mut done = 0;
    for seq in 1..=seqs {
        run_sequence(seq, steps, &mut s);
        done = seq;
        if s.failures.len() > 20 { break; }
    }
    let el = t0.elapsed().as_secs_f64();
    println!("loanr adversarial fuzzer: {done} sequences x {steps} steps");
    println!("{:<42} {:>8} {:>10}", "step kind", "sent", "succeeded");
    for (k, (n, ok)) in &s.by_kind { println!("{:<42} {:>8} {:>10}", k, n, ok); }
    println!("steps: {}, honest steps succeeded: {}, honest steps rejected by program rules: {}, liquidations: {}", s.steps, s.ok, s.rejected, s.liquidations);
    println!("adversarial steps: {}, rejected: {}", s.adversarial, s.adversarial_rejected);
    println!("runtime: {:.1}s", el);
    if s.failures.is_empty() {
        println!("OK: {done} sequences, {} steps, 0 invariant failures", s.steps);
    } else {
        for f in &s.failures { println!("FAIL {f}"); }
        println!("FAILED: {} invariant failures", s.failures.len());
        std::process::exit(1);
    }
}
