/-
  loanr proofs, part 1: the fixed rate curve and the fixed risk numbers.
  These are theorems about the program's own definitions in Loanr/Params.lean
  (the same functions the handlers call), not about a copy.
-/
import Loanr.Params

namespace Loanr.Proofs.Rates
open Loanr.Params

/-- The rate curve as plain natural-number math (no wraparound possible). -/
def rateSpec (u : Nat) : Nat :=
  if u ≤ 8000 then 100 + u * 900 / 8000
  else 1000 + (min u 10000 - 8000) * 4000 / 2000

/-- R5a. The program's rate function equals the published curve for every input. -/
theorem borrowRate_eq_spec (u : UInt64) : (borrowRateBps u).toNat = rateSpec u.toNat := by
  have hu := u.toNat_lt
  have hK : KINK_BPS.toNat = 8000 := rfl
  have hB : BPS.toNat = 10000 := rfl
  unfold borrowRateBps rateSpec
  by_cases h : u ≤ KINK_BPS
  · have h' : u.toNat ≤ 8000 := by rw [UInt64.le_iff_toNat_le, hK] at h; exact h
    simp only [h, ↓reduceIte, h']
    have m1 : (u * RATE_SLOPE1_BPS).toNat = u.toNat * 900 := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by show u.toNat * 900 < 2^64; omega)
    have d1 : (u * RATE_SLOPE1_BPS / KINK_BPS).toNat = u.toNat * 900 / 8000 := by
      rw [UInt64.toNat_div, m1]; rfl
    have a1 : (RATE_BASE_BPS + u * RATE_SLOPE1_BPS / KINK_BPS).toNat = 100 + u.toNat * 900 / 8000 := by
      rw [UInt64.toNat_add, d1]; exact Nat.mod_eq_of_lt (by show 100 + u.toNat * 900 / 8000 < 2^64; omega)
    exact a1
  · have h' : ¬ u.toNat ≤ 8000 := by rw [UInt64.le_iff_toNat_le, hK] at h; exact h
    simp only [h, ↓reduceIte, h']
    have hcap : (if u > BPS then BPS else u).toNat = min u.toNat 10000 := by
      by_cases hb : u > BPS
      · have hb' : 10000 < u.toNat := by rw [GT.gt, UInt64.lt_iff_toNat_lt, hB] at hb; exact hb
        simp only [hb, ↓reduceIte, hB]; omega
      · have hb' : ¬ 10000 < u.toNat := by rw [GT.gt, UInt64.lt_iff_toNat_lt, hB] at hb; exact hb
        simp only [hb, ↓reduceIte]; omega
    generalize hc : (if u > BPS then BPS else u) = c at hcap ⊢
    have hk : KINK_BPS ≤ c := by rw [UInt64.le_iff_toNat_le, hK, hcap]; omega
    have s1 : (c - KINK_BPS).toNat = min u.toNat 10000 - 8000 := by
      rw [UInt64.toNat_sub_of_le _ _ hk, hcap, hK]
    have m2 : ((c - KINK_BPS) * RATE_SLOPE2_BPS).toNat = (min u.toNat 10000 - 8000) * 4000 := by
      rw [UInt64.toNat_mul, s1]; exact Nat.mod_eq_of_lt (by show (min u.toNat 10000 - 8000) * 4000 < 2^64; omega)
    have d2 : ((c - KINK_BPS) * RATE_SLOPE2_BPS / (BPS - KINK_BPS)).toNat = (min u.toNat 10000 - 8000) * 4000 / 2000 := by
      rw [UInt64.toNat_div, m2]; rfl
    have a2 : (RATE_BASE_BPS + RATE_SLOPE1_BPS + (c - KINK_BPS) * RATE_SLOPE2_BPS / (BPS - KINK_BPS)).toNat
        = 1000 + (min u.toNat 10000 - 8000) * 4000 / 2000 := by
      rw [UInt64.toNat_add, d2]
      exact Nat.mod_eq_of_lt (by show 1000 + (min u.toNat 10000 - 8000) * 4000 / 2000 < 2^64; omega)
    exact a2

/-- R5b. Anchor points of the curve: 1% at 0, 10% at the 80% target, 50% at full use. -/
theorem rate_at_zero : borrowRateBps 0 = 100 := by decide
theorem rate_at_kink : borrowRateBps 8000 = 1000 := by decide
theorem rate_at_full : borrowRateBps 10000 = 5000 := by decide

/-- R5c. Utilization above 100% is treated as 100%: the rate never exceeds 50%. -/
theorem rate_le_max (u : UInt64) : (borrowRateBps u).toNat ≤ 5000 := by
  rw [borrowRate_eq_spec]; unfold rateSpec; split <;> omega

/-- R5d. The rate never drops below the 1% base. -/
theorem rate_ge_base (u : UInt64) : 100 ≤ (borrowRateBps u).toNat := by
  rw [borrowRate_eq_spec]; unfold rateSpec; split <;> omega

/-- R5e. Higher utilization never gives a lower rate (monotone over all inputs). -/
theorem rate_monotone (u v : UInt64) (h : u ≤ v) : (borrowRateBps u).toNat ≤ (borrowRateBps v).toNat := by
  have h' : u.toNat ≤ v.toNat := UInt64.le_iff_toNat_le.mp h
  rw [borrowRate_eq_spec, borrowRate_eq_spec]; unfold rateSpec
  split <;> split <;> omega

/-! ## Fixed risk numbers. Each selector can only return the published constant. -/

theorem ltv_values (a : UInt8) : ltvBps a = 7000 ∨ ltvBps a = 8000 := by
  unfold ltvBps; split <;> simp
theorem liqThreshold_values (a : UInt8) : liqThresholdBps a = 7800 ∨ liqThresholdBps a = 8500 := by
  unfold liqThresholdBps; split <;> simp
theorem liqBonus_values (a : UInt8) : liqBonusBps a = 500 ∨ liqBonusBps a = 400 := by
  unfold liqBonusBps; split <;> simp

/-- For each asset, the borrow limit is strictly below the liquidation threshold,
    and both are below 100%. -/
theorem ltv_lt_liqThreshold (a : UInt8) :
    (ltvBps a).toNat < (liqThresholdBps a).toNat ∧ (liqThresholdBps a).toNat < 10000 := by
  unfold ltvBps liqThresholdBps; split <;> decide

/-- Bonus is small enough that threshold x (1 + bonus) stays under 100%:
    a position at the threshold can be liquidated without the seize exceeding collateral. -/
theorem threshold_times_bonus_lt_one (a : UInt8) :
    (liqThresholdBps a).toNat * (10000 + (liqBonusBps a).toNat) < 10000 * 10000 := by
  unfold liqThresholdBps liqBonusBps; split <;> decide

end Loanr.Proofs.Rates
