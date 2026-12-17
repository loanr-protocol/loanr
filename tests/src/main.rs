//! LiteSVM tests for the loanr lending program (local only, no network).
//!
//! Run: cargo run --release  (expects ../build/loanr.so)

mod fuzz;
mod model;

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::{address, Address};
use solana_clock::Clock;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN_PROGRAM: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const PYTH_RECEIVER: Address = address!("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const WSOL_MINT: Address = address!("So11111111111111111111111111111111111111112");
const USDC_MINT: Address = address!("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"); // mainnet build copy
const FEED_SOL: &str = "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";
const FEED_USDC: &str = "eaa020c61cc479712813461ce153894a96a6c00b21ed0cfc2798d1f9a9e9c94a";
const PRICE_UPDATE_DISC: [u8; 8] = [34, 241, 35, 99, 157, 126, 244, 205];

const SOL: u64 = 1_000_000_000;
const USDC: u64 = 1_000_000;
const RENT_TOKEN: u64 = 2_039_280;
const START_TS: i64 = 1_800_000_000;
const ALL: u64 = u64::MAX;

const SOL_A: u8 = 0;
const USDC_A: u8 = 1;

// ---------- account builders ----------

fn hex32(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[44] = decimals; // supply stays 0; no authority
    d[45] = 1; // initialized
    d
}

fn token_data(mint: &Address, owner: &Address, amount: u64, native: bool) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1; // initialized
    if native {
        d[109..113].copy_from_slice(&1u32.to_le_bytes());
        d[113..121].copy_from_slice(&RENT_TOKEN.to_le_bytes());
    }
    d
}

fn price_data(feed: &str, price: i64, conf: u64, publish: i64) -> Vec<u8> {
    let mut d = vec![0u8; 134];
    d[0..8].copy_from_slice(&PRICE_UPDATE_DISC);
    d[40] = 1; // Full verification
    d[41..73].copy_from_slice(&hex32(feed));
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[81..89].copy_from_slice(&conf.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&publish.to_le_bytes());
    d[101..109].copy_from_slice(&publish.to_le_bytes());
    d
}

struct Env {
    svm: LiteSVM,
    program: Address,
    payer: Keypair,
    market: Address,
    auth: Address,
    bump: u8,
    sol_vault: Address,
    usdc_vault: Address,
    pyth_sol: Address,
    pyth_usdc: Address,
}

impl Env {
    fn new() -> Env {
        let so_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../build/loanr.so");
        let so = std::fs::read(so_path).expect("build the program first");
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
        let sol_vault = Address::new_unique();
        let usdc_vault = Address::new_unique();
        let pyth_sol = Address::new_unique();
        let pyth_usdc = Address::new_unique();
        let mut env = Env { svm, program, payer, market, auth, bump, sol_vault, usdc_vault, pyth_sol, pyth_usdc };
        env.put_token(sol_vault, WSOL_MINT, auth, 0);
        env.put_token(usdc_vault, USDC_MINT, auth, 0);
        env.set_price(SOL_A, 150_00000000, 0, START_TS);
        env.set_price(USDC_A, 1_00000000, 0, START_TS);
        env
    }

    fn put_token(&mut self, addr: Address, mint: Address, owner: Address, amount: u64) {
        let native = mint == WSOL_MINT;
        let lamports = if native { RENT_TOKEN + amount } else { RENT_TOKEN };
        self.svm.set_account(addr, Account { lamports, data: token_data(&mint, &owner, amount, native), owner: TOKEN_PROGRAM, ..Default::default() }).unwrap();
    }

    fn new_token(&mut self, mint: Address, owner: Address, amount: u64) -> Address {
        let a = Address::new_unique();
        self.put_token(a, mint, owner, amount);
        a
    }

    fn new_position(&mut self) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: 10_000_000, data: vec![0u8; 128], owner: self.program, ..Default::default() }).unwrap();
        a
    }

    fn user(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.airdrop(&k.pubkey(), 10 * SOL).unwrap();
        k
    }

    fn set_price(&mut self, asset: u8, price: i64, conf: u64, publish: i64) {
        let (addr, feed) = if asset == SOL_A { (self.pyth_sol, FEED_SOL) } else { (self.pyth_usdc, FEED_USDC) };
        self.svm.set_account(addr, Account { lamports: 2_000_000, data: price_data(feed, price, conf, publish), owner: PYTH_RECEIVER, ..Default::default() }).unwrap();
    }

    fn now(&self) -> i64 {
        self.svm.get_sysvar::<Clock>().unix_timestamp
    }

    fn warp(&mut self, secs: i64) {
        let mut clk = self.svm.get_sysvar::<Clock>();
        clk.unix_timestamp += secs;
        clk.slot += (secs as u64) * 2 + 1;
        self.svm.set_sysvar::<Clock>(&clk);
        self.svm.expire_blockhash();
    }

    fn send(&mut self, signer: &Keypair, ix: Instruction) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new(&[ix], Some(&self.payer.pubkey()));
        let signers: Vec<&Keypair> = if signer.pubkey() == self.payer.pubkey() { vec![&self.payer] } else { vec![&self.payer, signer] };
        let tx = Transaction::new(&signers, msg, bh);
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => Err(format!("{:?} | logs: {:?}", e.err, e.meta.logs)),
        }
    }

    fn mint_of(asset: u8) -> Address { if asset == SOL_A { WSOL_MINT } else { USDC_MINT } }
    fn vault_of(&self, asset: u8) -> Address { if asset == SOL_A { self.sol_vault } else { self.usdc_vault } }

    // ---------- instructions ----------

    fn ix_init(&self) -> Instruction {
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(self.market, false),
                AccountMeta::new_readonly(self.auth, false),
                AccountMeta::new(self.sol_vault, false),
                AccountMeta::new(self.usdc_vault, false),
                AccountMeta::new_readonly(WSOL_MINT, false),
                AccountMeta::new_readonly(USDC_MINT, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM, false),
            ],
            data: vec![0, self.bump],
        }
    }

    fn ix_simple(&self, op: u8, user: &Address, pos: &Address, asset: u8, tok: &Address, amount: u64) -> Instruction {
        let mut data = vec![op, asset];
        data.extend_from_slice(&amount.to_le_bytes());
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new_readonly(*user, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(*pos, false),
                AccountMeta::new_readonly(Self::mint_of(asset), false),
                AccountMeta::new(self.vault_of(asset), false),
                AccountMeta::new(*tok, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM, false),
            ],
            data,
        }
    }

    fn ix_priced(&self, op: u8, user: &Address, pos: &Address, asset: u8, tok: &Address, amount: u64) -> Instruction {
        let mut data = vec![op, asset];
        data.extend_from_slice(&amount.to_le_bytes());
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new_readonly(*user, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(*pos, false),
                AccountMeta::new_readonly(self.auth, false),
                AccountMeta::new_readonly(Self::mint_of(asset), false),
                AccountMeta::new(self.vault_of(asset), false),
                AccountMeta::new(*tok, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                AccountMeta::new_readonly(self.pyth_sol, false),
                AccountMeta::new_readonly(self.pyth_usdc, false),
            ],
            data,
        }
    }

    fn deposit(&mut self, u: &Keypair, pos: &Address, asset: u8, tok: &Address, amount: u64) -> Result<u64, String> {
        let ix = self.ix_simple(1, &u.pubkey(), pos, asset, tok, amount);
        self.send(u, ix)
    }
    fn withdraw(&mut self, u: &Keypair, pos: &Address, asset: u8, tok: &Address, shares: u64) -> Result<u64, String> {
        let ix = self.ix_priced(2, &u.pubkey(), pos, asset, tok, shares);
        self.send(u, ix)
    }
    fn borrow(&mut self, u: &Keypair, pos: &Address, asset: u8, tok: &Address, amount: u64) -> Result<u64, String> {
        let ix = self.ix_priced(3, &u.pubkey(), pos, asset, tok, amount);
        self.send(u, ix)
    }
    fn repay(&mut self, u: &Keypair, pos: &Address, asset: u8, tok: &Address, amount: u64) -> Result<u64, String> {
        let ix = self.ix_simple(4, &u.pubkey(), pos, asset, tok, amount);
        self.send(u, ix)
    }
    fn liquidate(&mut self, l: &Keypair, pos: &Address, lpos: &Address, da: u8, ca: u8, ldtok: &Address, amount: u64) -> Result<u64, String> {
        let mut data = vec![5, da, ca];
        data.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new_readonly(l.pubkey(), true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(*pos, false),
                AccountMeta::new(*lpos, false),
                AccountMeta::new_readonly(Self::mint_of(da), false),
                AccountMeta::new(self.vault_of(da), false),
                AccountMeta::new(*ldtok, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM, false),
                AccountMeta::new_readonly(self.pyth_sol, false),
                AccountMeta::new_readonly(self.pyth_usdc, false),
            ],
            data,
        };
        self.send(l, ix)
    }

    // ---------- reads ----------

    fn balance(&self, tok: &Address) -> u64 {
        let d = self.svm.get_account(tok).unwrap().data;
        u64::from_le_bytes(d[64..72].try_into().unwrap())
    }
    fn mkt(&self, off: usize) -> u64 {
        let d = self.svm.get_account(&self.market).unwrap().data;
        u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
    }
    fn reserve(&self, asset: u8, field: usize) -> u64 { self.mkt(120 + 48 * asset as usize + field) }
    fn pos(&self, pos: &Address, off: usize) -> u64 {
        let d = self.svm.get_account(pos).unwrap().data;
        u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
    }
    fn shares(&self, pos: &Address, asset: u8) -> u64 { self.pos(pos, 72 + 8 * asset as usize) }
    fn debt(&self, pos: &Address, asset: u8) -> u64 { self.pos(pos, 88 + 16 * asset as usize) }

    /// Internal cash must equal the vault token balance (no stray donations in tests).
    fn check_cash(&self) {
        for a in [SOL_A, USDC_A] {
            assert_eq!(self.reserve(a, 0), self.balance(&self.vault_of(a)), "cash != vault balance for asset {a}");
        }
    }
}

// ---------- test runner ----------

struct Run { pass: u32, fail: u32 }
impl Run {
    fn ok(&mut self, name: &str, r: Result<u64, String>) -> u64 {
        match r {
            Ok(cu) => { self.pass += 1; println!("PASS  {name} ({cu} CU)"); cu }
            Err(e) => { self.fail += 1; println!("FAIL  {name}: expected success, got {e}"); 0 }
        }
    }
    fn err(&mut self, name: &str, r: Result<u64, String>, code: &str) {
        match r {
            Ok(_) => { self.fail += 1; println!("FAIL  {name}: expected error {code}, got success"); }
            Err(e) if e.contains(code) => { self.pass += 1; println!("PASS  {name} (rejected: {code})"); }
            Err(e) => { self.fail += 1; println!("FAIL  {name}: expected {code}, got {e}"); }
        }
    }
    fn check(&mut self, name: &str, cond: bool, detail: String) {
        if cond { self.pass += 1; println!("PASS  {name}"); } else { self.fail += 1; println!("FAIL  {name}: {detail}"); }
    }
}

const E_OVER_LIMIT: &str = "Custom(9)";
const E_NOT_LIQ: &str = "Custom(10)";
const E_TOO_LARGE: &str = "Custom(11)";
const E_NO_CASH: &str = "Custom(12)";
const E_CAP: &str = "Custom(13)";
const E_NOT_OWNER: &str = "Custom(16)";
const E_SAME_ASSET: &str = "Custom(17)";
const E_PRICE_OWNER: &str = "Custom(4)";
const E_WRONG_FEED: &str = "Custom(6)";
const E_STALE: &str = "Custom(7)";
const E_BAD_FORMAT: &str = "Custom(5)";
const E_CONF: &str = "Custom(8)";
const E_BAD_VAULT: &str = "Custom(3)";
const E_BAD_MINT: &str = "Custom(2)";

fn main() {
    let mut t = Run { pass: 0, fail: 0 };
    let mut e = Env::new();

    // --- init guards (fresh markets) ---
    {
        let mut e2 = Env::new();
        let p2 = e2.payer.insecure_clone();
        let mut ix = e2.ix_init();
        ix.data[1] = e2.bump.wrapping_sub(1);
        { let res = e2.send(&p2, ix); println!("      detail: {:?}", res.as_ref().err().map(|s| s.chars().take(160).collect::<String>())); t.err("init with a wrong PDA bump rejected", res, "InstructionError"); }
        let stranger = Address::new_unique();
        let sv = e2.sol_vault;
        e2.put_token(sv, WSOL_MINT, stranger, 0);
        let ix = e2.ix_init();
        t.err("init with a vault not owned by the PDA rejected", e2.send(&p2, ix), E_BAD_VAULT);
        e2.put_token(sv, WSOL_MINT, e2.auth, 5 * SOL);
        let ix = e2.ix_init();
        t.err("init with a non-empty vault rejected", e2.send(&p2, ix), E_BAD_VAULT);
    }

    // --- init ---
    let ix = e.ix_init();
    let payer = e.payer.insecure_clone();
    t.ok("init market", e.send(&payer, ix.clone()));
    t.check("market magic set", e.mkt(0) == 0x314b52414d524e4c, format!("{:x}", e.mkt(0)));
    t.check("borrow index starts at 1.0", e.reserve(SOL_A, 32) == 1_000_000_000_000_000, String::new());
    t.err("init twice rejected", e.send(&payer, ix), "AccountAlreadyInitialized");

    // --- suppliers ---
    let alice = e.user();
    let a_pos = e.new_position();
    let a_usdc = e.new_token(USDC_MINT, alice.pubkey(), 5_000 * USDC);
    t.ok("alice supplies 1,000 USDC", e.deposit(&alice, &a_pos, USDC_A, &a_usdc, 1_000 * USDC));
    t.check("alice got 1,000 USDC of shares", e.shares(&a_pos, USDC_A) == 1_000 * USDC, format!("{}", e.shares(&a_pos, USDC_A)));

    let bob = e.user();
    let b_pos = e.new_position();
    let b_sol = e.new_token(WSOL_MINT, bob.pubkey(), 20 * SOL);
    let b_usdc = e.new_token(USDC_MINT, bob.pubkey(), 0);
    t.ok("bob supplies 10 SOL", e.deposit(&bob, &b_pos, SOL_A, &b_sol, 10 * SOL));
    e.check_cash();

    // carol adds cash so the limit tests hit the borrow limit, not the cash check
    let carol = e.user();
    let c_pos = e.new_position();
    let c_usdc = e.new_token(USDC_MINT, carol.pubkey(), 1_000 * USDC);
    t.ok("carol supplies 1,000 USDC", e.deposit(&carol, &c_pos, USDC_A, &c_usdc, 1_000 * USDC));

    // --- borrow limit: 10 SOL x $150 x 70% = $1,050 ---
    t.err("bob borrow 1,051 USDC over limit", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 1_051 * USDC), E_OVER_LIMIT);
    t.err("bob cannot borrow SOL he supplies", e.borrow(&bob, &b_pos, SOL_A, &b_sol, SOL), E_SAME_ASSET);
    let mallory = e.user();
    let m_usdc = e.new_token(USDC_MINT, mallory.pubkey(), 0);
    t.err("stranger cannot borrow on bob's position", e.borrow(&mallory, &b_pos, USDC_A, &m_usdc, USDC), E_NOT_OWNER);
    t.err("stranger cannot withdraw bob's SOL", e.withdraw(&mallory, &b_pos, SOL_A, &b_sol, ALL), E_NOT_OWNER);

    // --- Pyth checks ---
    let now = e.now();
    e.set_price(SOL_A, 150_00000000, 0, now - 61);
    t.err("stale SOL price rejected", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 100 * USDC), E_STALE);
    e.set_price(SOL_A, 150_00000000, 4_00000000, now);
    t.err("wide confidence rejected", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 100 * USDC), E_CONF);
    e.set_price(SOL_A, 150_00000000, 0, now);
    {
        // USDC feed posted in the SOL slot
        let d = price_data(FEED_USDC, 150_00000000, 0, now);
        e.svm.set_account(e.pyth_sol, Account { lamports: 2_000_000, data: d, owner: PYTH_RECEIVER, ..Default::default() }).unwrap();
        t.err("wrong feed id rejected", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 100 * USDC), E_WRONG_FEED);
        let d = price_data(FEED_SOL, 150_00000000, 0, now);
        let fake_owner = Address::new_unique();
        e.svm.set_account(e.pyth_sol, Account { lamports: 2_000_000, data: d, owner: fake_owner, ..Default::default() }).unwrap();
        t.err("price not owned by Pyth rejected", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 100 * USDC), E_PRICE_OWNER);
        e.set_price(SOL_A, 150_00000000, 0, now);
    }
    // confidence inside the 2% band lowers the borrow limit: (150-1) x 10 x 70% = 1,043
    e.set_price(SOL_A, 150_00000000, 1_00000000, now);
    t.err("borrow 1,045 rejected with SOL conf $1", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 1_045 * USDC), E_OVER_LIMIT);
    e.set_price(SOL_A, 150_00000000, 0, now);

    t.ok("carol withdraws all (no debt, same time)", e.withdraw(&carol, &c_pos, USDC_A, &c_usdc, ALL));
    t.check("carol got exactly 1,000 USDC back", e.balance(&c_usdc) == 1_000 * USDC, format!("{}", e.balance(&c_usdc)));

    // --- account spoofing ---
    {
        let fake_vault = e.new_token(USDC_MINT, e.auth, 0);
        let mut ix = e.ix_priced(3, &bob.pubkey(), &b_pos, USDC_A, &b_usdc, USDC);
        ix.accounts[5] = AccountMeta::new(fake_vault, false);
        t.err("borrow from a vault not in the market rejected", e.send(&bob, ix), E_BAD_VAULT);
        let mut ix = e.ix_priced(3, &bob.pubkey(), &b_pos, USDC_A, &b_usdc, USDC);
        ix.accounts[4] = AccountMeta::new_readonly(WSOL_MINT, false);
        t.err("borrow with the wrong mint rejected", e.send(&bob, ix), E_BAD_MINT);
        let mut ix = e.ix_priced(3, &bob.pubkey(), &b_pos, USDC_A, &b_usdc, USDC);
        ix.accounts[7] = AccountMeta::new_readonly(Address::new_unique(), false);
        t.err("fake token program rejected", e.send(&bob, ix), "IncorrectProgramId");
    }

    // --- borrow 800 USDC: utilization 80%, rate 10% a year ---
    t.ok("bob borrows 800 USDC", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 800 * USDC));
    t.check("bob received 800 USDC", e.balance(&b_usdc) == 800 * USDC, format!("{}", e.balance(&b_usdc)));
    e.check_cash();
    t.err("alice cannot withdraw cash that is lent out", e.withdraw(&alice, &a_pos, USDC_A, &a_usdc, ALL), E_NO_CASH);
    t.err("bob cannot pull SOL that backs the loan", e.withdraw(&bob, &b_pos, SOL_A, &b_sol, ALL), E_OVER_LIMIT);

    // --- one year passes ---
    e.warp(31_536_000);
    let now = e.now();
    e.set_price(SOL_A, 150_00000000, 0, now);
    e.set_price(USDC_A, 1_00000000, 0, now);
    // touch the market with a tiny deposit so interest accrues
    t.ok("alice supplies 1 USDC (accrues interest)", e.deposit(&alice, &a_pos, USDC_A, &a_usdc, USDC));
    let borrows = e.reserve(USDC_A, 8);
    let reserve = e.reserve(USDC_A, 16);
    t.check("one year at 80% utilization adds 10% to borrows", borrows == 880 * USDC, format!("borrows {borrows}"));
    t.check("10% of interest kept as reserve", reserve == 8 * USDC, format!("reserve {reserve}"));

    // --- liquidation ---
    let liz = e.user();
    let l_usdc = e.new_token(USDC_MINT, liz.pubkey(), 2_000 * USDC);
    let l_sol = e.new_token(WSOL_MINT, liz.pubkey(), 0);
    let l_pos = e.new_position();
    t.err("healthy position cannot be liquidated", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 100 * USDC), E_NOT_LIQ);
    // SOL falls to $100: collateral $1,000, liquidation limit 78% = $780 < debt $880
    e.set_price(SOL_A, 100_00000000, 0, now);
    t.err("repay over 50% of debt rejected", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 441 * USDC), E_TOO_LARGE);
    t.ok("liquidate 440 USDC of bob's debt", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 440 * USDC));
    // seize = 440 x 1.05 / 100 = 4.62 SOL, paid as SOL supply shares
    t.check("liquidator got 4.62 SOL of shares", e.shares(&l_pos, SOL_A) == 4_620_000_000, format!("{}", e.shares(&l_pos, SOL_A)));
    t.check("bob has 5.38 SOL of shares left", e.shares(&b_pos, SOL_A) == 5_380_000_000, format!("{}", e.shares(&b_pos, SOL_A)));
    t.ok("liquidator withdraws the seized SOL", e.withdraw(&liz, &l_pos, SOL_A, &l_sol, ALL));
    t.check("liquidator holds 4.62 SOL", e.balance(&l_sol) == 4_620_000_000, format!("{}", e.balance(&l_sol)));
    t.check("bob's debt is 440 USDC", e.debt(&b_pos, USDC_A) == 440 * USDC, format!("{}", e.debt(&b_pos, USDC_A)));
    e.check_cash();

    // --- repay and exit ---
    t.ok("bob repays all", e.repay(&bob, &b_pos, USDC_A, &b_usdc, ALL));
    t.check("bob has no debt", e.debt(&b_pos, USDC_A) == 0, String::new());
    // stale prices do not block a supplier without debt
    e.set_price(SOL_A, 100_00000000, 0, now - 3_600);
    t.ok("bob withdraws all SOL with a stale price (no debt)", e.withdraw(&bob, &b_pos, SOL_A, &b_sol, ALL));
    t.check("bob got 5.38 SOL back", e.balance(&b_sol) == 10 * SOL + 5_380_000_000, format!("{}", e.balance(&b_sol)));
    t.ok("alice withdraws all USDC", e.withdraw(&alice, &a_pos, USDC_A, &a_usdc, ALL));
    let a_bal = e.balance(&a_usdc);
    // alice put in 1,001 and earns 90% of 80 interest = 72
    t.check("alice earned interest (about 72 USDC)", a_bal >= 5_000 * USDC + 71 * USDC && a_bal <= 5_000 * USDC + 72 * USDC, format!("{a_bal}"));
    t.check("reserve stays in the pool", e.reserve(USDC_A, 0) >= 8 * USDC - 2, format!("cash left {}", e.reserve(USDC_A, 0)));
    e.check_cash();

    // --- deposit cap ---
    let whale = e.user();
    let w_pos = e.new_position();
    let w_usdc = e.new_token(USDC_MINT, whale.pubkey(), 2_000_000 * USDC);
    t.err("deposit over the 1,000,000 USDC cap rejected", e.deposit(&whale, &w_pos, USDC_A, &w_usdc, 1_000_001 * USDC), E_CAP);

    // --- no other instruction exists ---
    let ix = Instruction { program_id: e.program, accounts: vec![AccountMeta::new(e.market, false)], data: vec![6] };
    t.err("unknown instruction 6 rejected", e.send(&payer, ix), "InvalidInstructionData");

    no_cash_liquidation(&mut t);
    bad_debt_write_off(&mut t);
    oracle_edges(&mut t);
    rounding_edges(&mut t);
    fuzz_runs(&mut t);

    println!("\n{} passed, {} failed", t.pass, t.fail);
    if t.fail > 0 { std::process::exit(1); }
}

/// Liquidation while the collateral reserve's cash is fully lent out.
fn no_cash_liquidation(t: &mut Run) {
    println!("\n-- liquidation with no free collateral cash --");
    let mut e = Env::new();
    let payer = e.payer.insecure_clone();
    let ix = e.ix_init();
    t.ok("init market (scenario 2)", e.send(&payer, ix));

    let alice = e.user();
    let a_pos = e.new_position();
    let a_usdc = e.new_token(USDC_MINT, alice.pubkey(), 2_000 * USDC);
    t.ok("alice supplies 2,000 USDC", e.deposit(&alice, &a_pos, USDC_A, &a_usdc, 2_000 * USDC));

    let bob = e.user();
    let b_pos = e.new_position();
    let b_sol = e.new_token(WSOL_MINT, bob.pubkey(), 10 * SOL);
    let b_usdc = e.new_token(USDC_MINT, bob.pubkey(), 0);
    t.ok("bob supplies 10 SOL", e.deposit(&bob, &b_pos, SOL_A, &b_sol, 10 * SOL));
    t.ok("bob borrows 1,000 USDC", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 1_000 * USDC));

    let dave = e.user();
    let d_pos = e.new_position();
    let d_usdc = e.new_token(USDC_MINT, dave.pubkey(), 3_000 * USDC);
    let d_sol = e.new_token(WSOL_MINT, dave.pubkey(), 0);
    t.ok("dave supplies 3,000 USDC", e.deposit(&dave, &d_pos, USDC_A, &d_usdc, 3_000 * USDC));
    t.ok("dave borrows all 10 SOL in the pool", e.borrow(&dave, &d_pos, SOL_A, &d_sol, 10 * SOL));
    t.check("SOL reserve has no free cash", e.reserve(SOL_A, 0) == 0 && e.balance(&e.sol_vault) == 0, format!("cash {}", e.reserve(SOL_A, 0)));

    // SOL to $120: bob's collateral $1,200, liquidation limit $936 < debt $1,000
    let now = e.now();
    e.set_price(SOL_A, 120_00000000, 0, now);
    let d_usdc2 = e.new_token(USDC_MINT, dave.pubkey(), 1_000 * USDC);
    t.err("liquidator with SOL debt cannot take SOL shares", e.liquidate(&dave, &b_pos, &d_pos, USDC_A, SOL_A, &d_usdc2, 100 * USDC), E_SAME_ASSET);

    let liz = e.user();
    let l_pos = e.new_position();
    let l_usdc = e.new_token(USDC_MINT, liz.pubkey(), 1_000 * USDC);
    let l_sol = e.new_token(WSOL_MINT, liz.pubkey(), 0);
    t.ok("liquidate 500 USDC with zero SOL cash", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 500 * USDC));
    // 500 x 1.05 / 120 = 4.375 SOL of shares
    t.check("liquidator got 4.375 SOL of shares", e.shares(&l_pos, SOL_A) == 4_375_000_000, format!("{}", e.shares(&l_pos, SOL_A)));
    t.check("bob keeps 5.625 SOL of shares", e.shares(&b_pos, SOL_A) == 5_625_000_000, format!("{}", e.shares(&b_pos, SOL_A)));
    t.check("bob's debt is 500 USDC", e.debt(&b_pos, USDC_A) == 500 * USDC, format!("{}", e.debt(&b_pos, USDC_A)));
    t.check("SOL cash still zero, shares only moved", e.reserve(SOL_A, 0) == 0 && e.reserve(SOL_A, 24) == 10 * SOL, format!("shares {}", e.reserve(SOL_A, 24)));
    t.check("repaid USDC reached the vault", e.balance(&l_usdc) == 500 * USDC, format!("{}", e.balance(&l_usdc)));
    e.check_cash();
    t.err("liquidator cannot withdraw while SOL is lent out", e.withdraw(&liz, &l_pos, SOL_A, &l_sol, ALL), E_NO_CASH);
    t.err("bob is healthy again", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 100 * USDC), E_NOT_LIQ);

    t.ok("dave repays 10 SOL", e.repay(&dave, &d_pos, SOL_A, &d_sol, ALL));
    t.ok("liquidator withdraws once cash is back", e.withdraw(&liz, &l_pos, SOL_A, &l_sol, ALL));
    t.check("liquidator holds 4.375 SOL", e.balance(&l_sol) == 4_375_000_000, format!("{}", e.balance(&l_sol)));
    e.check_cash();
}

/// A position whose collateral runs out: leftover debt is written off,
/// reserve first, then suppliers.
fn bad_debt_write_off(t: &mut Run) {
    println!("\n-- bad debt write-off --");
    let mut e = Env::new();
    let payer = e.payer.insecure_clone();
    let ix = e.ix_init();
    t.ok("init market (scenario 3)", e.send(&payer, ix));

    let alice = e.user();
    let a_pos = e.new_position();
    let a_usdc = e.new_token(USDC_MINT, alice.pubkey(), 1_000 * USDC);
    t.ok("alice supplies 1,000 USDC", e.deposit(&alice, &a_pos, USDC_A, &a_usdc, 1_000 * USDC));
    let bob = e.user();
    let b_pos = e.new_position();
    let b_sol = e.new_token(WSOL_MINT, bob.pubkey(), 10 * SOL);
    let b_usdc = e.new_token(USDC_MINT, bob.pubkey(), 0);
    t.ok("bob supplies 10 SOL", e.deposit(&bob, &b_pos, SOL_A, &b_sol, 10 * SOL));
    t.ok("bob borrows 1,000 USDC (100% utilization)", e.borrow(&bob, &b_pos, USDC_A, &b_usdc, 1_000 * USDC));

    // one year at 100% utilization: 50% rate, borrows 1,500, reserve 50
    e.warp(31_536_000);
    let now = e.now();
    e.set_price(SOL_A, 50_00000000, 0, now);
    e.set_price(USDC_A, 1_00000000, 0, now);

    let liz = e.user();
    let l_pos = e.new_position();
    let l_usdc = e.new_token(USDC_MINT, liz.pubkey(), 1_000 * USDC);
    let l_sol = e.new_token(WSOL_MINT, liz.pubkey(), 0);
    t.ok("liquidate 750 USDC after a SOL crash to $50", e.liquidate(&liz, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, 750 * USDC));
    t.check("liquidator took all 10 SOL of shares (capped)", e.shares(&l_pos, SOL_A) == 10 * SOL, format!("{}", e.shares(&l_pos, SOL_A)));
    t.check("bob's leftover debt written off", e.debt(&b_pos, USDC_A) == 0 && e.shares(&b_pos, SOL_A) == 0, format!("debt {}", e.debt(&b_pos, USDC_A)));
    t.check("USDC borrows cleared", e.reserve(USDC_A, 8) == 0, format!("{}", e.reserve(USDC_A, 8)));
    t.check("reserve absorbed first (50 USDC used)", e.reserve(USDC_A, 16) == 0, format!("{}", e.reserve(USDC_A, 16)));
    t.ok("alice withdraws what is left", e.withdraw(&alice, &a_pos, USDC_A, &a_usdc, ALL));
    t.check("alice gets the 750 USDC in the pool", e.balance(&a_usdc) == 750 * USDC, format!("{}", e.balance(&a_usdc)));
    t.ok("liquidator withdraws 10 SOL", e.withdraw(&liz, &l_pos, SOL_A, &l_sol, ALL));
    t.check("pools empty and balanced", e.reserve(USDC_A, 0) == 0 && e.reserve(SOL_A, 0) == 0, String::new());
    e.check_cash();
}

/// Randomized differential runs against the reference model.
fn fuzz_runs(t: &mut Run) {
    println!("\n-- randomized runs vs reference model --");
    let seeds: u64 = std::env::var("FUZZ_SEEDS").ok().and_then(|v| v.parse().ok()).unwrap_or(24);
    let steps: usize = std::env::var("FUZZ_STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(400);
    let verbose = std::env::var("FUZZ_VERBOSE").is_ok();
    let (mut ops, mut ok, mut liqs, mut wos) = (0, 0, 0, 0);
    for seed in 1..=seeds {
        let s = fuzz::run(seed, steps, verbose);
        ops += s.ops; ok += s.ok; liqs += s.liquidations; wos += s.write_offs;
        t.check(&format!("fuzz seed {seed}: {} ops, {} succeeded, {} liquidations", s.ops, s.ok, s.liquidations), s.mismatches == 0, "see mismatch above".into());
    }
    println!("fuzz total: {ops} ops, {ok} succeeded, {liqs} liquidations, {wos} emptied positions");
}

/// Exact Pyth boundaries: 60s age both ways, 2% confidence, format fields.
fn oracle_edges(t: &mut Run) {
    println!("\n-- Pyth price edges --");
    let mut e = Env::new();
    let payer = e.payer.insecure_clone();
    let ix = e.ix_init();
    t.ok("init market (oracle edges)", e.send(&payer, ix));
    let lp = e.user();
    let lp_pos = e.new_position();
    let lp_usdc = e.new_token(USDC_MINT, lp.pubkey(), 10_000 * USDC);
    t.ok("lp supplies 10,000 USDC", e.deposit(&lp, &lp_pos, USDC_A, &lp_usdc, 10_000 * USDC));
    let b = e.user();
    let b_pos = e.new_position();
    let b_sol = e.new_token(WSOL_MINT, b.pubkey(), 10 * SOL);
    let b_usdc = e.new_token(USDC_MINT, b.pubkey(), 0);
    t.ok("borrower supplies 10 SOL", e.deposit(&b, &b_pos, SOL_A, &b_sol, 10 * SOL));
    let now = e.now();
    let p = 150_00000000i64;
    e.set_price(USDC_A, 1_00000000, 0, now);
    e.set_price(SOL_A, p, 0, now - 60);
    t.ok("price exactly 60s old accepted", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC));
    e.set_price(SOL_A, p, 0, now - 61);
    t.err("price 61s old rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_STALE);
    e.set_price(SOL_A, p, 0, now + 60);
    t.ok("publish 60s ahead of the clock accepted", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC));
    e.set_price(SOL_A, p, 0, now + 61);
    t.err("publish 61s ahead rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_STALE);
    e.set_price(SOL_A, p, (p as u64) * 200 / 10_000, now);
    t.ok("confidence exactly 2% accepted", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC));
    e.set_price(SOL_A, p, (p as u64) * 200 / 10_000 + 1, now);
    t.err("confidence 2% + 1 rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_CONF);
    e.set_price(USDC_A, 1_00000000, 2_000_001, now);
    e.set_price(SOL_A, p, 0, now);
    t.err("wide USDC confidence rejected too", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_CONF);
    e.set_price(USDC_A, 1_00000000, 0, now);
    let put = |e: &mut Env, d: Vec<u8>| { let a = e.pyth_sol; e.svm.set_account(a, Account { lamports: 2_000_000, data: d, owner: PYTH_RECEIVER, ..Default::default() }).unwrap(); };
    let mut d = price_data(FEED_SOL, p, 0, now); d[40] = 0;
    put(&mut e, d);
    t.err("partially verified update rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    let mut d = price_data(FEED_SOL, p, 0, now); d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    put(&mut e, d);
    t.err("unexpected exponent rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    put(&mut e, price_data(FEED_SOL, -p, 0, now));
    t.err("negative price rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    put(&mut e, price_data(FEED_SOL, 0, 0, now));
    t.err("zero price rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    let mut d = price_data(FEED_SOL, p, 0, now); d[0] ^= 1;
    put(&mut e, d);
    t.err("wrong account discriminator rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    put(&mut e, price_data(FEED_SOL, p, 0, now)[..100].to_vec());
    t.err("short price account rejected", e.borrow(&b, &b_pos, USDC_A, &b_usdc, USDC), E_BAD_FORMAT);
    e.set_price(SOL_A, p, 0, now);
    // stale prices also block liquidation, never let it run on old data
    e.set_price(SOL_A, 50_00000000, 0, now - 61);
    let l = e.user();
    let l_pos = e.new_position();
    let l_usdc = e.new_token(USDC_MINT, l.pubkey(), 1_000 * USDC);
    t.err("liquidation on a stale price rejected", e.liquidate(&l, &b_pos, &l_pos, USDC_A, SOL_A, &l_usdc, USDC), E_STALE);
    e.set_price(SOL_A, p, 0, now);
    t.err("same position as target and liquidator position rejected", e.liquidate(&l, &b_pos, &b_pos, USDC_A, SOL_A, &l_usdc, USDC), "InvalidAccountData");
    e.check_cash();
}

/// Rounding: dust deposits and withdrawals never mint or pay value from nothing.
fn rounding_edges(t: &mut Run) {
    println!("\n-- rounding edges --");
    let mut e = Env::new();
    let payer = e.payer.insecure_clone();
    let ix = e.ix_init();
    t.ok("init market (rounding)", e.send(&payer, ix));
    let a = e.user();
    let a_pos = e.new_position();
    let a_usdc = e.new_token(USDC_MINT, a.pubkey(), 1_000 * USDC);
    let b = e.user();
    let b_pos = e.new_position();
    let b_sol = e.new_token(WSOL_MINT, b.pubkey(), 100 * SOL);
    let b_usdc = e.new_token(USDC_MINT, b.pubkey(), 0);
    t.ok("a supplies 1,000 USDC", e.deposit(&a, &a_pos, USDC_A, &a_usdc, 1_000 * USDC));
    t.ok("b supplies 100 SOL", e.deposit(&b, &b_pos, SOL_A, &b_sol, 100 * SOL));
    t.ok("b borrows 900 USDC", e.borrow(&b, &b_pos, USDC_A, &b_usdc, 900 * USDC));
    // years of high utilization: one USDC share becomes worth more than one base unit
    e.warp(365 * 86_400);
    let n = e.now(); e.set_price(SOL_A, 150_00000000, 0, n); e.set_price(USDC_A, 1_00000000, 0, n);
    let c = e.user();
    let c_pos = e.new_position();
    let c_usdc = e.new_token(USDC_MINT, c.pubkey(), 10 * USDC);
    t.ok("touch: c supplies 10 USDC", e.deposit(&c, &c_pos, USDC_A, &c_usdc, 10 * USDC));
    let ts = e.reserve(USDC_A, 24);
    let assets = e.reserve(USDC_A, 0) + e.reserve(USDC_A, 8) - e.reserve(USDC_A, 16);
    t.check("share price above 1 after interest", assets > ts, format!("assets {assets} shares {ts}"));
    t.err("1 base-unit deposit that mints 0 shares rejected", e.deposit(&c, &c_pos, USDC_A, &c_usdc, 1), "Custom(14)");
    let before = e.balance(&c_usdc);
    let held = e.shares(&c_pos, USDC_A);
    t.ok("c withdraws 1 share", e.withdraw(&c, &c_pos, USDC_A, &c_usdc, 1));
    let got = e.balance(&c_usdc) - before;
    let fair = (assets as u128 / ts as u128) as u64;
    t.check("1 share pays the floor of its value, never more", got <= fair + 1 && got >= 1, format!("got {got} fair {fair}"));
    t.ok("c withdraws the rest", e.withdraw(&c, &c_pos, USDC_A, &c_usdc, ALL));
    let back = e.balance(&c_usdc);
    t.check("round trip never profits", back <= 10 * USDC, format!("back {back} of {}", 10 * USDC));
    t.check("c position empty", e.shares(&c_pos, USDC_A) == 0, format!("held before {held}"));
    e.check_cash();
}
