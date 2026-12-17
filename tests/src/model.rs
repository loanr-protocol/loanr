//! Reference model of the loanr market, written from the spec (not from the
//! program source). u128 intermediates; any result that would not fit in u64
//! counts as a failure, like the program's checked math.

pub const BPS: u128 = 10_000;
pub const YEAR: u128 = 31_536_000;
pub const INDEX_ONE: u64 = 1_000_000_000_000_000;
pub const MAX_AGE: i64 = 60;
pub const MAX_CONF_BPS: u128 = 200;
pub const CLOSE_FACTOR_BPS: u128 = 5_000;
pub const RESERVE_FACTOR_BPS: u128 = 1_000;
pub const UNIT: [u128; 2] = [1_000_000_000, 1_000_000];
pub const LTV: [u128; 2] = [7_000, 8_000];
pub const LIQ_T: [u128; 2] = [7_800, 8_500];
pub const BONUS: [u128; 2] = [500, 400];
pub const CAP: [u128; 2] = [10_000_000_000_000, 1_000_000_000_000];

pub type R<T> = Result<T, &'static str>;

fn fit(x: u128) -> R<u64> { if x <= u64::MAX as u128 { Ok(x as u64) } else { Err("overflow") } }
fn md(a: u64, b: u64, d: u64) -> R<u64> {
    if d == 0 { return Err("div0"); }
    fit(a as u128 * b as u128 / d as u128)
}
fn md_up(a: u64, b: u64, d: u64) -> R<u64> {
    if d == 0 { return Err("div0"); }
    let n = a as u128 * b as u128;
    fit((n + d as u128 - 1) / d as u128)
}
fn add(a: u64, b: u64) -> R<u64> { a.checked_add(b).ok_or("overflow") }
fn sat(a: u64, b: u64) -> u64 { a.saturating_sub(b) }

/// Yearly borrow rate in bps: 1% base, 10% at 80% utilization, 50% at 100%.
pub fn rate_bps(util: u64) -> u64 {
    let u = util.min(10_000) as u128;
    let r = if u <= 8_000 { 100 + u * 900 / 8_000 } else { 1_000 + (u - 8_000) * 4_000 / 2_000 };
    r as u64
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Reserve { pub cash: u64, pub borrows: u64, pub reserve: u64, pub shares: u64, pub index: u64 }

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Pos { pub open: bool, pub owner: usize, pub shares: [u64; 2], pub debt: [u64; 2], pub snap: [u64; 2] }

#[derive(Clone, Copy, Debug)]
pub struct Price { pub price: u64, pub conf: u64, pub publish: i64 }

#[derive(Clone, Debug)]
pub struct Model {
    pub r: [Reserve; 2],
    pub last_ts: u64,
    pub pos: Vec<Pos>,
    pub wallet: Vec<[u64; 2]>,
    pub vault: [u64; 2],
}

impl Reserve {
    pub fn assets(&self) -> R<u64> { Ok(sat(add(self.cash, self.borrows)?, self.reserve)) }
    pub fn to_amount(&self, shares: u64) -> R<u64> {
        if shares == 0 || self.shares == 0 { return Ok(0); }
        md(shares, self.assets()?, self.shares)
    }
}

pub fn price_ok(p: &Price, now: i64) -> R<()> {
    if p.price == 0 || p.price >= 1 << 63 { return Err("price"); }
    if p.publish + MAX_AGE < now || p.publish > now + MAX_AGE { return Err("stale"); }
    if p.conf as u128 > p.price as u128 * MAX_CONF_BPS / BPS { return Err("conf"); }
    Ok(())
}

impl Model {
    /// Borrowable amount of asset a for position p right now (ignores accrual
    /// since the last touch), using the conservative prices the program uses.
    pub fn capacity(&self, p: usize, a: usize, px: &[Price; 2]) -> u64 {
        let lo = [px[0].price.saturating_sub(px[0].conf), px[1].price.saturating_sub(px[1].conf)];
        let hi = [px[0].price + px[0].conf, px[1].price + px[1].conf];
        match self.values(p, lo, hi) {
            Ok((d, bl, _)) if bl > d => ((bl - d) as u128 * UNIT[a] / hi[a] as u128) as u64,
            _ => 0,
        }
    }

    pub fn new(users: usize, ts: u64, wallet: [u64; 2]) -> Model {
        let r = Reserve { index: INDEX_ONE, ..Default::default() };
        Model { r: [r, r], last_ts: ts, pos: vec![Pos::default(); users], wallet: vec![wallet; users], vault: [0, 0] }
    }

    fn accrue(&mut self, now: u64) -> R<()> {
        for a in 0..2 {
            let r = &mut self.r[a];
            if now > self.last_ts && r.borrows > 0 {
                let assets = r.assets()?;
                let util = if assets == 0 || r.borrows == 0 { 0 } else if r.borrows >= assets { 10_000 } else { md(r.borrows, 10_000, assets)? };
                let rate = rate_bps(util);
                let d_idx = md(r.index, rate * (now - self.last_ts), (BPS * YEAR) as u64)?;
                let new_idx = add(r.index, d_idx)?;
                let new_bor = md(r.borrows, new_idx, r.index)?;
                let interest = new_bor - r.borrows;
                let to_res = md(interest, RESERVE_FACTOR_BPS as u64, BPS as u64)?;
                r.reserve = add(r.reserve, to_res)?;
                r.index = new_idx;
                r.borrows = new_bor;
            }
        }
        if now > self.last_ts { self.last_ts = now; }
        Ok(())
    }

    fn refresh(&mut self, p: usize, a: usize) -> R<()> {
        let idx = self.r[a].index;
        let q = &mut self.pos[p];
        if q.debt[a] == 0 || q.snap[a] == 0 || q.snap[a] >= idx { q.snap[a] = idx; }
        else { q.debt[a] = md_up(q.debt[a], idx, q.snap[a])?; q.snap[a] = idx; }
        Ok(())
    }

    fn open(&mut self, p: usize, owner: usize, may_open: bool) -> R<()> {
        if !self.pos[p].open {
            if !may_open { return Err("uninitialized"); }
            self.pos[p] = Pos { open: true, owner, shares: [0, 0], debt: [0, 0], snap: [self.r[0].index, self.r[1].index] };
        }
        Ok(())
    }

    /// (debt value, borrow limit, liquidation limit), all floor, 1e8 USD.
    pub fn values(&self, p: usize, cp: [u64; 2], dp: [u64; 2]) -> R<(u64, u64, u64)> {
        let q = &self.pos[p];
        let mut debt = 0u64; let mut bl = 0u64; let mut ll = 0u64;
        for a in 0..2 {
            let c = self.r[a].to_amount(q.shares[a])?;
            let v = md(c, cp[a], UNIT[a] as u64)?;
            debt = add(debt, md(q.debt[a], dp[a], UNIT[a] as u64)?)?;
            bl = add(bl, md(v, LTV[a] as u64, BPS as u64)?)?;
            ll = add(ll, md(v, LIQ_T[a] as u64, BPS as u64)?)?;
        }
        Ok((debt, bl, ll))
    }

    fn within_limit(&self, p: usize, px: &[Price; 2], now: i64) -> R<()> {
        let q = &self.pos[p];
        if q.debt[0] == 0 && q.debt[1] == 0 { return Ok(()); }
        price_ok(&px[0], now)?; price_ok(&px[1], now)?;
        let lo = [px[0].price - px[0].conf, px[1].price - px[1].conf];
        let hi = [add(px[0].price, px[0].conf)?, add(px[1].price, px[1].conf)?];
        let (d, bl, _) = self.values(p, lo, hi)?;
        if d > bl { return Err("over limit"); }
        Ok(())
    }

    pub fn deposit(&mut self, u: usize, p: usize, a: usize, amount: u64, now: i64) -> R<()> {
        if amount == 0 { return Err("zero"); }
        self.accrue(now as u64)?;
        self.open(p, u, true)?;
        if self.pos[p].owner != u { return Err("owner"); }
        if self.pos[p].debt[a] != 0 { return Err("same asset"); }
        let r = self.r[a];
        let assets = r.assets()?;
        if add(assets, amount)? as u128 > CAP[a] { return Err("cap"); }
        let shares = if r.shares == 0 { amount } else { if assets == 0 { return Err("empty"); } md(amount, r.shares, assets)? };
        if shares == 0 { return Err("zero shares"); }
        if self.wallet[u][a] < amount { return Err("funds"); }
        self.wallet[u][a] -= amount; self.vault[a] += amount;
        self.r[a].cash = add(self.r[a].cash, amount)?;
        self.r[a].shares = add(r.shares, shares)?;
        self.pos[p].shares[a] = add(self.pos[p].shares[a], shares)?;
        Ok(())
    }

    pub fn withdraw(&mut self, u: usize, p: usize, a: usize, req: u64, px: &[Price; 2], now: i64) -> R<()> {
        if req == 0 { return Err("zero"); }
        self.accrue(now as u64)?;
        self.open(p, u, false)?;
        if self.pos[p].owner != u { return Err("owner"); }
        self.refresh(p, 0)?; self.refresh(p, 1)?;
        let held = self.pos[p].shares[a];
        let shares = if req == u64::MAX { held } else { req };
        if shares == 0 || shares > held { return Err("too much"); }
        let amount = self.r[a].to_amount(shares)?;
        if amount == 0 { return Err("zero"); }
        if amount > self.r[a].cash { return Err("cash"); }
        self.pos[p].shares[a] = held - shares;
        self.r[a].shares -= shares;
        self.r[a].cash -= amount;
        self.within_limit(p, px, now)?;
        self.vault[a] -= amount; self.wallet[u][a] += amount;
        Ok(())
    }

    pub fn borrow(&mut self, u: usize, p: usize, a: usize, amount: u64, px: &[Price; 2], now: i64) -> R<()> {
        if amount == 0 { return Err("zero"); }
        self.accrue(now as u64)?;
        self.open(p, u, false)?;
        if self.pos[p].owner != u { return Err("owner"); }
        self.refresh(p, 0)?; self.refresh(p, 1)?;
        if self.pos[p].shares[a] != 0 { return Err("same asset"); }
        if amount > self.r[a].cash { return Err("cash"); }
        self.pos[p].debt[a] = add(self.pos[p].debt[a], amount)?;
        self.r[a].borrows = add(self.r[a].borrows, amount)?;
        self.r[a].cash -= amount;
        self.within_limit(p, px, now)?;
        self.vault[a] -= amount; self.wallet[u][a] += amount;
        Ok(())
    }

    pub fn repay(&mut self, payer: usize, p: usize, a: usize, req: u64, now: i64) -> R<()> {
        if req == 0 { return Err("zero"); }
        self.accrue(now as u64)?;
        self.open(p, payer, false)?;
        self.refresh(p, a)?;
        let debt = self.pos[p].debt[a];
        let pay = req.min(debt);
        if pay == 0 { return Err("zero"); }
        if self.wallet[payer][a] < pay { return Err("funds"); }
        self.wallet[payer][a] -= pay; self.vault[a] += pay;
        self.pos[p].debt[a] = debt - pay;
        self.r[a].borrows = sat(self.r[a].borrows, pay);
        self.r[a].cash = add(self.r[a].cash, pay)?;
        Ok(())
    }

    fn write_off(&mut self, p: usize) {
        if self.pos[p].shares[0] != 0 || self.pos[p].shares[1] != 0 { return; }
        for a in 0..2 {
            let d = self.pos[p].debt[a];
            if d == 0 { continue; }
            let absorbed = d.min(self.r[a].reserve);
            self.r[a].reserve -= absorbed;
            self.r[a].borrows = sat(self.r[a].borrows, d);
            self.pos[p].debt[a] = 0;
        }
    }

    pub fn liquidate(&mut self, liq: usize, target: usize, lpos: usize, da: usize, ca: usize, repay: u64, px: &[Price; 2], now: i64) -> R<()> {
        if da == ca { return Err("same asset"); }
        if repay == 0 { return Err("zero"); }
        if target == lpos { return Err("dup"); }
        self.accrue(now as u64)?;
        self.open(target, liq, false)?;
        self.open(lpos, liq, true)?;
        if self.pos[lpos].owner != liq { return Err("owner"); }
        self.refresh(target, 0)?; self.refresh(target, 1)?; self.refresh(lpos, ca)?;
        if self.pos[lpos].debt[ca] != 0 { return Err("same asset"); }
        price_ok(&px[0], now)?; price_ok(&px[1], now)?;
        let p = [px[0].price, px[1].price];
        let (dv, _, ll) = self.values(target, p, p)?;
        if dv <= ll { return Err("healthy"); }
        let debt = self.pos[target].debt[da];
        let close = md(debt, CLOSE_FACTOR_BPS as u64, BPS as u64)?;
        let max_repay = if close == 0 { debt } else { close };
        if repay > max_repay { return Err("too large"); }
        let repay_usd = md(repay, p[da], UNIT[da] as u64)?;
        let seize_usd = md(repay_usd, (BPS + BONUS[ca]) as u64, BPS as u64)?;
        let seize = md(seize_usd, UNIT[ca] as u64, p[ca])?;
        let r = self.r[ca];
        let assets = r.assets()?;
        if r.shares == 0 || assets == 0 { return Err("empty"); }
        let held = self.pos[target].shares[ca];
        let want = md(seize, r.shares, assets)?;
        let shares = want.min(held);
        if shares == 0 { return Err("zero shares"); }
        if self.wallet[liq][da] < repay { return Err("funds"); }
        self.pos[target].debt[da] = debt - repay;
        self.r[da].borrows = sat(self.r[da].borrows, repay);
        self.r[da].cash = add(self.r[da].cash, repay)?;
        self.pos[target].shares[ca] = held - shares;
        self.pos[lpos].shares[ca] = add(self.pos[lpos].shares[ca], shares)?;
        self.write_off(target);
        self.wallet[liq][da] -= repay; self.vault[da] += repay;
        Ok(())
    }
}
