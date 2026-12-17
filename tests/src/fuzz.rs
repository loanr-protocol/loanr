//! Randomized differential test: every operation runs on the program (LiteSVM)
//! and on the reference model. Success/failure and the full state must match
//! after every step. Each run ends by unwinding every position.

use crate::model::{self, Model, Price};
use crate::*;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn range(&mut self, lo: u64, hi: u64) -> u64 { lo + self.below(hi - lo + 1) }
    /// Log-spread amount in base units up to max_units whole units.
    fn amount(&mut self, unit: u64, max_units: u64) -> u64 {
        match self.below(10) {
            0 => 1,
            1 => self.range(1, unit),
            _ => {
                let mag = 10u64.pow(self.below(5) as u32);
                (self.range(1, max_units) * unit / mag).max(1)
            }
        }
    }
}

const USERS: usize = 5;
const WALLET: [u64; 2] = [1_000_000 * SOL, 100_000_000 * USDC];

struct Actor { kp: Keypair, pos: Address, lpos: Address, tok: [Address; 2] }

pub struct FuzzStats { pub ops: u64, pub ok: u64, pub liquidations: u64, pub write_offs: u64, pub mismatches: u64 }

fn price_of(e: &Env, a: u8) -> Price {
    let addr = if a == SOL_A { e.pyth_sol } else { e.pyth_usdc };
    let d = e.svm.get_account(&addr).unwrap().data;
    Price {
        price: u64::from_le_bytes(d[73..81].try_into().unwrap()),
        conf: u64::from_le_bytes(d[81..89].try_into().unwrap()),
        publish: i64::from_le_bytes(d[93..101].try_into().unwrap()),
    }
}

fn compare(e: &Env, m: &Model, actors: &[Actor]) -> Result<(), String> {
    for a in 0..2u8 {
        let r = &m.r[a as usize];
        let got = [e.reserve(a, 0), e.reserve(a, 8), e.reserve(a, 16), e.reserve(a, 24), e.reserve(a, 32)];
        let want = [r.cash, r.borrows, r.reserve, r.shares, r.index];
        if got != want { return Err(format!("reserve {a}: program {got:?} model {want:?}")); }
        if e.balance(&e.vault_of(a)) != m.vault[a as usize] { return Err(format!("vault {a}: {} vs {}", e.balance(&e.vault_of(a)), m.vault[a as usize])); }
    }
    if e.mkt(16) != m.last_ts { return Err(format!("last_ts {} vs {}", e.mkt(16), m.last_ts)); }
    for (i, ac) in actors.iter().enumerate() {
        for (pi, addr) in [(i, ac.pos), (USERS + i, ac.lpos)] {
            let q = &m.pos[pi];
            let open = e.pos(&addr, 0) != 0;
            if open != q.open { return Err(format!("pos {pi} open {open} vs {}", q.open)); }
            if !open { continue; }
            let got = [e.pos(&addr, 72), e.pos(&addr, 80), e.pos(&addr, 88), e.pos(&addr, 96), e.pos(&addr, 104), e.pos(&addr, 112)];
            let want = [q.shares[0], q.shares[1], q.debt[0], q.snap[0], q.debt[1], q.snap[1]];
            if got != want { return Err(format!("pos {pi}: program {got:?} model {want:?}")); }
        }
        for a in 0..2u8 {
            if e.balance(&ac.tok[a as usize]) != m.wallet[i][a as usize] { return Err(format!("wallet {i}/{a}")); }
        }
    }
    // model-independent invariants
    for a in 0..2usize {
        let total: u64 = m.pos.iter().map(|p| p.shares[a]).sum();
        if total != m.r[a].shares { return Err(format!("share sum {total} != total {} (asset {a})", m.r[a].shares)); }
    }
    Ok(())
}

fn set_prices(e: &mut Env, rng: &mut Rng, sane: bool) {
    let now = e.now();
    let cur = u64::from_le_bytes(e.svm.get_account(&e.pyth_sol).unwrap().data[73..81].try_into().unwrap()) as i64;
    let pct = match rng.below(5) { 0 => rng.range(55, 80), 1 => rng.range(80, 97), 2 => rng.range(97, 103), 3 => rng.range(103, 120), _ => rng.range(120, 160) } as i64;
    let sol = (cur * pct / 100).clamp(5 * 100_000_000, 2_000 * 100_000_000);
    let usdc = rng.range(98_000_000, 102_000_000) as i64;
    let (cs, cu, age) = if sane {
        (0, 0, 0)
    } else {
        let cs = match rng.below(4) { 0 => 0, 1 => sol as u64 / 1000, 2 => sol as u64 * 2 / 100, _ => sol as u64 * 3 / 100 };
        let cu = match rng.below(3) { 0 => 0, 1 => usdc as u64 / 1000, _ => usdc as u64 * 3 / 100 };
        let age = match rng.below(6) { 0 => 61, 1 => -61, 2 => 60, _ => rng.below(30) as i64 };
        (cs, cu, age)
    };
    e.set_price(SOL_A, sol, cs, now - age);
    e.set_price(USDC_A, usdc, cu, now - if rng.below(5) == 0 { age } else { 0 });
}

pub fn run(seed: u64, steps: usize, verbose: bool) -> FuzzStats {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut e = Env::new();
    let payer = e.payer.insecure_clone();
    let ix = e.ix_init();
    e.send(&payer, ix).expect("init");
    let mut actors = Vec::new();
    for _ in 0..USERS {
        let kp = e.user();
        let pos = e.new_position();
        let lpos = e.new_position();
        let t0 = e.new_token(WSOL_MINT, kp.pubkey(), WALLET[0]);
        let t1 = e.new_token(USDC_MINT, kp.pubkey(), WALLET[1]);
        actors.push(Actor { kp, pos, lpos, tok: [t0, t1] });
    }
    let mut m = Model::new(USERS * 2, e.mkt(16), WALLET);
    m.wallet.truncate(USERS);
    let mut st = FuzzStats { ops: 0, ok: 0, liquidations: 0, write_offs: 0, mismatches: 0 };
    let mut history: Vec<String> = Vec::new();

    // two withdraw passes: the second picks up dust that later exits handed to earlier skips
    for step in 0..steps + 8 * USERS {
        let unwinding = step >= steps;
        let now = e.now();
        let px = [price_of(&e, SOL_A), price_of(&e, USDC_A)];
        let u = rng.below(USERS as u64) as usize;
        let a = rng.below(2) as u8;
        let unit = [SOL, USDC][a as usize];
        let maxu = [500, 50_000][a as usize];
        let kind = if unwinding { 100 + (step - steps) as u64 } else { rng.below(100) };
        let (desc, got, want): (String, Result<u64, String>, model::R<()>);
        if unwinding {
            // unwind: fresh sane prices, every debt repaid, then every share withdrawn
            if step == steps {
                set_prices(&mut e, &mut rng, true);
                for pidx in 0..USERS * 2 {
                    let i = pidx % USERS;
                    let paddr = if pidx < USERS { actors[i].pos } else { actors[i].lpos };
                    let (kp, tok) = (actors[i].kp.insecure_clone(), actors[i].tok);
                    for ra in 0..2u8 {
                        if !m.pos[pidx].open { continue; }
                        let mut mm = m.clone();
                        let w = mm.repay(i, pidx, ra as usize, ALL, now);
                        let g = e.repay(&kp, &paddr, ra, &tok[ra as usize], ALL);
                        if w.is_ok() != g.is_ok() {
                            st.mismatches += 1;
                            println!("MISMATCH seed {seed} unwind repay pos {pidx} asset {ra}: program {:?} model {:?}", g.map_err(|x| short(&x)), w);
                            return st;
                        }
                        if w.is_ok() { m = mm; }
                    }
                }
            }
            let k = step - steps;
            let i = k % USERS;
            let phase = (k / USERS) % 4;
            let px = [price_of(&e, SOL_A), price_of(&e, USDC_A)];
            let ac = &actors[i];
            let (kp, pos, lpos, tok) = (ac.kp.insecure_clone(), ac.pos, ac.lpos, ac.tok);
            let (pa, pidx, paddr) = match phase { 0 => (0u8, i, pos), 1 => (1u8, i, pos), 2 => (0u8, USERS + i, lpos), _ => (1u8, USERS + i, lpos) };
            let mut mm = m.clone();
            want = mm.withdraw(i, pidx, pa as usize, ALL, &px, now);
            got = e.withdraw(&kp, &paddr, pa, &tok[pa as usize], ALL);
            desc = format!("unwind withdraw user {i} pos {pidx} asset {pa}");
            if want.is_ok() { m = mm; }
            let _ = kind;
        } else if kind < 25 {
            let amt = rng.amount(unit, maxu);
            let ac = &actors[u];
            let (kp, pos, tok) = (ac.kp.insecure_clone(), ac.pos, ac.tok[a as usize]);
            let mut mm = m.clone();
            want = mm.deposit(u, u, a as usize, amt, now);
            got = e.deposit(&kp, &pos, a, &tok, amt);
            desc = format!("deposit u{u} a{a} {amt}");
            if want.is_ok() { m = mm; }
        } else if kind < 40 {
            let held = m.pos[u].shares[a as usize];
            let req = match rng.below(4) { 0 => ALL, 1 => (held / rng.range(1, 4)).max(1), 2 => 1, _ => rng.amount(unit, maxu) };
            let ac = &actors[u];
            let (kp, pos, tok) = (ac.kp.insecure_clone(), ac.pos, ac.tok[a as usize]);
            let mut mm = m.clone();
            want = mm.withdraw(u, u, a as usize, req, &px, now);
            got = e.withdraw(&kp, &pos, a, &tok, req);
            desc = format!("withdraw u{u} a{a} {req}");
            if want.is_ok() { m = mm; }
        } else if kind < 60 {
            let cap = m.capacity(u, a as usize, &px);
            let amt = if cap > 0 && rng.below(2) == 0 { (cap as u128 * rng.range(85, 101) as u128 / 100) as u64 } else { rng.amount(unit, maxu / 2) }.max(1);
            let ac = &actors[u];
            let (kp, pos, tok) = (ac.kp.insecure_clone(), ac.pos, ac.tok[a as usize]);
            let mut mm = m.clone();
            want = mm.borrow(u, u, a as usize, amt, &px, now);
            got = e.borrow(&kp, &pos, a, &tok, amt);
            desc = format!("borrow u{u} a{a} {amt}");
            if want.is_ok() { m = mm; }
        } else if kind < 72 {
            let target = if rng.below(4) == 0 { rng.below(USERS as u64) as usize } else { u };
            let req = if rng.below(3) == 0 { ALL } else { rng.amount(unit, maxu / 4) };
            let ac = &actors[u];
            let (kp, tok) = (ac.kp.insecure_clone(), ac.tok[a as usize]);
            let tpos = actors[target].pos;
            let mut mm = m.clone();
            want = mm.repay(u, target, a as usize, req, now);
            got = e.repay(&kp, &tpos, a, &tok, req);
            desc = format!("repay u{u} for u{target} a{a} {req}");
            if want.is_ok() { m = mm; }
        } else if kind < 84 {
            // usually aim at a position with debt, debt asset = the one it owes
            let mut target = rng.below(USERS as u64) as usize;
            let mut da = a;
            if rng.below(4) != 0 {
                if let Some(t) = (0..USERS).map(|k| (k + target) % USERS).find(|&k| m.pos[k].debt != [0, 0]) {
                    target = t;
                    da = if m.pos[t].debt[0] != 0 { 0 } else { 1 };
                }
            }
            let ca = 1 - da;
            let unit = [SOL, USDC][da as usize];
            let maxu = [500, 50_000][da as usize];
            let debt = m.pos[target].debt[da as usize];
            let req = match rng.below(3) { 0 => (debt / 2).max(1), 1 => (debt / rng.range(3, 20)).max(1), _ => rng.amount(unit, maxu / 4) };
            let ac = &actors[u];
            let (kp, lpos, tok) = (ac.kp.insecure_clone(), ac.lpos, ac.tok[da as usize]);
            let tpos = actors[target].pos;
            let mut mm = m.clone();
            want = mm.liquidate(u, target, USERS + u, da as usize, ca as usize, req, &px, now);
            got = e.liquidate(&kp, &tpos, &lpos, da, ca, &tok, req);
            desc = format!("liquidate u{u} -> u{target} debt a{da} {req}");
            if want.is_ok() {
                st.liquidations += 1;
                if m.pos[target].shares != [0, 0] && mm.pos[target].shares == [0, 0] && (m.pos[target].debt != [0, 0]) { st.write_offs += 1; }
                m = mm;
            }
        } else if kind < 92 {
            let secs = match rng.below(4) { 0 => rng.range(1, 60), 1 => rng.range(60, 86_400), 2 => rng.range(86_400, 30 * 86_400), _ => rng.range(30 * 86_400, 365 * 86_400) } as i64;
            e.warp(secs);
            set_prices(&mut e, &mut rng, true);
            st.ops += 1;
            history.push(format!("warp {secs}s"));
            continue;
        } else {
            let sane = rng.below(2) == 0;
            set_prices(&mut e, &mut rng, sane);
            st.ops += 1;
            let p = [price_of(&e, SOL_A), price_of(&e, USDC_A)];
            history.push(format!("prices sol {} conf {} age {} / usdc {} conf {} age {}", p[0].price, p[0].conf, e.now() - p[0].publish, p[1].price, p[1].conf, e.now() - p[1].publish));
            continue;
        }
        st.ops += 1;
        let line = format!("{desc}: program {} / model {}", if got.is_ok() { "ok".to_string() } else { short(got.as_ref().err().unwrap()) }, match &want { Ok(_) => "ok", Err(s) => s });
        history.push(line.clone());
        if verbose { println!("  {line}"); }
        if got.is_ok() != want.is_ok() {
            st.mismatches += 1;
            println!("MISMATCH seed {seed} step {step}: {line}");
            for h in history.iter().rev().take(12).rev() { println!("    {h}"); }
            return st;
        }
        if got.is_ok() { st.ok += 1; }
        if let Err(msg) = compare(&e, &m, &actors) {
            st.mismatches += 1;
            println!("STATE MISMATCH seed {seed} step {step} after {desc}: {msg}");
            for h in history.iter().rev().take(12).rev() { println!("    {h}"); }
            return st;
        }
    }
    // after the unwind every debt is repaid and every share with any value is withdrawn
    for a in 0..2 {
        let r = &m.r[a];
        let debts: u64 = m.pos.iter().map(|p| p.debt[a]).sum();
        let stuck: u64 = m.pos.iter().map(|p| r.to_amount(p.shares[a]).unwrap_or(u64::MAX)).sum();
        if stuck != 0 || debts != 0 || r.borrows != 0 {
            st.mismatches += 1;
            println!("UNWIND INCOMPLETE seed {seed} asset {a}: value left {stuck} debts {debts} cash {} borrows {} reserve {}", r.cash, r.borrows, r.reserve);
        } else if verbose {
            println!("  asset {a} after unwind: cash {} borrows {} reserve {} dust shares {}", r.cash, r.borrows, r.reserve, r.shares);
        }
    }
    st
}

fn short(s: &str) -> String { s.split(" | ").next().unwrap_or(s).to_string() }
