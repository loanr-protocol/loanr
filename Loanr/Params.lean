/-
  loanr market parameters.

  Every number the program runs with lives here as a constant. There is no
  instruction that writes any of them: changing a value means building a new
  program.
-/
import LeanSVM

namespace Loanr.Params

/-! ## Units -/

/-- Basis points: 10000 = 100%. -/
abbrev BPS : UInt64 := 10000
abbrev SECONDS_PER_YEAR : UInt64 := 31536000
/-- Fixed-point one for borrow indexes (1e15). -/
abbrev INDEX_ONE : UInt64 := 1000000000000000
/-- "All" sentinel for withdraw and repay amounts. -/
abbrev ALL : UInt64 := 0xFFFFFFFFFFFFFFFF

/-! ## Assets: 0 = SOL (wrapped SOL mint), 1 = USDC -/

abbrev ASSET_SOL  : UInt8 := 0
abbrev ASSET_USDC : UInt8 := 1

abbrev SOL_DECIMALS  : UInt8 := 9
abbrev USDC_DECIMALS : UInt8 := 6
abbrev SOL_UNIT  : UInt64 := 1000000000
abbrev USDC_UNIT : UInt64 := 1000000

/-! ## Risk parameters (site spec sheet) -/

abbrev SOL_LTV_BPS            : UInt64 := 7000  -- borrow limit 70%
abbrev USDC_LTV_BPS           : UInt64 := 8000  -- borrow limit 80%
abbrev SOL_LIQ_THRESHOLD_BPS  : UInt64 := 7800  -- liquidation threshold 78%
abbrev USDC_LIQ_THRESHOLD_BPS : UInt64 := 8500  -- liquidation threshold 85%
abbrev SOL_LIQ_BONUS_BPS      : UInt64 := 500   -- liquidation bonus 5%
abbrev USDC_LIQ_BONUS_BPS     : UInt64 := 400   -- liquidation bonus 4%
abbrev RESERVE_FACTOR_BPS     : UInt64 := 1000  -- share of interest kept as reserve 10%

/-! ## Rate curve (site rate model: 1% base, 10% at the 80% target, 50% at 100%) -/

abbrev KINK_BPS        : UInt64 := 8000
abbrev RATE_BASE_BPS   : UInt64 := 100
abbrev RATE_SLOPE1_BPS : UInt64 := 900
abbrev RATE_SLOPE2_BPS : UInt64 := 4000

/-! ## Program-side limits not stated on the site -/

/-- Most of one debt a single liquidation may repay: 50%. -/
abbrev CLOSE_FACTOR_BPS  : UInt64 := 5000
/-- Oldest Pyth price accepted, in seconds. -/
abbrev MAX_PRICE_AGE_SECS : UInt64 := 60
/-- Widest Pyth confidence accepted, as a share of price: 2%. -/
abbrev MAX_CONF_BPS : UInt64 := 200
/-- Hard deposit caps (total supplied per reserve), in base units. -/
abbrev SOL_DEPOSIT_CAP  : UInt64 := 10000000000000      -- 10,000 SOL
abbrev USDC_DEPOSIT_CAP : UInt64 := 1000000000000       -- 1,000,000 USDC

/-! ## Per-asset selectors -/

@[inline] def ltvBps (a : UInt8) : UInt64 := if a == ASSET_SOL then SOL_LTV_BPS else USDC_LTV_BPS
@[inline] def liqThresholdBps (a : UInt8) : UInt64 :=
  if a == ASSET_SOL then SOL_LIQ_THRESHOLD_BPS else USDC_LIQ_THRESHOLD_BPS
@[inline] def liqBonusBps (a : UInt8) : UInt64 := if a == ASSET_SOL then SOL_LIQ_BONUS_BPS else USDC_LIQ_BONUS_BPS
@[inline] def decimals (a : UInt8) : UInt8 := if a == ASSET_SOL then SOL_DECIMALS else USDC_DECIMALS
@[inline] def unit (a : UInt8) : UInt64 := if a == ASSET_SOL then SOL_UNIT else USDC_UNIT
@[inline] def depositCap (a : UInt8) : UInt64 := if a == ASSET_SOL then SOL_DEPOSIT_CAP else USDC_DEPOSIT_CAP

/-! ## Rate curve as a pure function -/

/-- Yearly borrow rate in bps for a utilization in bps. Utilization above 100% is
    treated as 100%. This is the only rate function the program uses. -/
def borrowRateBps (utilBps : UInt64) : UInt64 :=
  if utilBps <= KINK_BPS then
    RATE_BASE_BPS + utilBps * RATE_SLOPE1_BPS / KINK_BPS
  else
    let u := if utilBps > BPS then BPS else utilBps
    RATE_BASE_BPS + RATE_SLOPE1_BPS + (u - KINK_BPS) * RATE_SLOPE2_BPS / (BPS - KINK_BPS)

end Loanr.Params
