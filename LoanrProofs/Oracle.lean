/-
  loanr proofs, part 3: the Pyth price check (Loanr/Oracle.lean readPrice).
  Source-level theorems about the program's own readPrice function.
-/
import LoanrProofs.Source

namespace Loanr.Proofs.Oracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps Loanr.Proofs.Source

instance feedIs_pure (p : Ptr) (a : UInt8) : PureOp (feedIs p a) := by
  unfold feedIs; exact inferInstance

/-- R7a. A price the program accepts passed every check, read off the price account
    as it was when the instruction ran: Pyth receiver owner, PriceUpdateV2 format,
    Full verification, the fixed feed for the asset, positive price, publish time at
    most 60 s old, and confidence at most 2% of price. -/
theorem readPrice_ok {acc : AccountView} {a : UInt8} {now price conf : UInt64} {s s' : SvmState}
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : readPrice acc a now s = .ok (price, conf) s') :
    price = s.readU64 (acc.dataPtr + PU_PRICE) ∧
    conf = s.readU64 (acc.dataPtr + PU_CONF) ∧
    (s.readU64 (acc.ownerPtr + 0) = PYTH_RECEIVER_W0 ∧ s.readU64 (acc.ownerPtr + 8) = PYTH_RECEIVER_W1 ∧
      s.readU64 (acc.ownerPtr + 16) = PYTH_RECEIVER_W2 ∧ s.readU64 (acc.ownerPtr + 24) = PYTH_RECEIVER_W3) ∧
    s.readU64 (acc.dataPtr + 0) = PRICE_UPDATE_DISC ∧
    s.readU8 (acc.dataPtr + PU_VERIFY) = 1 ∧
    feedIs (acc.dataPtr + PU_FEED) a s = .ok true s ∧
    0 < price.toNat ∧ price.toNat < 2 ^ 63 ∧
    now.toNat ≤ (s.readU64 (acc.dataPtr + PU_PUBLISH)).toNat + 60 ∧
    (now.toNat + 60 < 2 ^ 64 → (s.readU64 (acc.dataPtr + PU_PUBLISH)).toNat ≤ now.toNat + 60) ∧
    conf.toNat * 10000 ≤ price.toNat * 200 := by
  unfold readPrice at h
  svm_peel_all h
  rename_i hDup hOwner hLen hDisc hVer fb hF hFeed hExpo hPrice hPubLt hFresh
  have hFut := hg
  obtain ⟨q, s1, hq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  svm_peel_all h
  have hConf := hg
  have hr := ((pure_ok_iff _ _ _ _).mp h).1
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  unfold mulDivDown at hq
  have ⟨_, hqv, _, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64_lift hsp hq
  have hfb : fb = true := by simpa using hFeed
  subst hfb
  try simp only [Bool.and_eq_true, decide_eq_true_eq] at hPrice
  try simp only [decide_eq_true_eq] at hConf
  obtain ⟨hP0, hP1⟩ := hPrice
  have hP0' := UInt64.lt_iff_toNat_lt.mp hP0
  have hP1' := UInt64.lt_iff_toNat_lt.mp hP1
  have hPub' := UInt64.lt_iff_toNat_lt.mp hPubLt
  have hC' := UInt64.le_iff_toNat_le.mp hConf
  have hFr' := UInt64.le_iff_toNat_le.mp hFresh
  have hFu' := UInt64.le_iff_toNat_le.mp hFut
  simp only [MAX_PRICE_AGE_SECS, MAX_CONF_BPS, BPS, UInt64.toNat_add, UInt64.reduceToNat] at hFr' hFu' hqv hP0' hP1' hPub'
  refine ⟨rfl, rfl, by simpa [and_assoc] using hOwner, hDisc, hVer, hF, hP0', (by have : (2:Nat)^63 = 9223372036854775808 := rfl; omega), ?_, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at hFr'; omega
  · intro hn; rw [Nat.mod_eq_of_lt hn] at hFu'; omega
  · have := Nat.div_mul_le_self ((s.readU64 (acc.dataPtr + PU_PRICE)).toNat * 200) 10000
    rw [hqv] at hC'
    exact Nat.le_trans (Nat.mul_le_mul_right _ hC') this

/-- R7b. A stale price is always rejected: if the posted price is more than 60 s
    older than the clock, readPrice cannot succeed. -/
theorem readPrice_rejects_stale {acc : AccountView} {a : UInt8} {now : UInt64} {s s' : SvmState}
    {r : UInt64 × UInt64} (hsp : 8 ≤ s.stackSp.toNat)
    (hstale : (s.readU64 (acc.dataPtr + PU_PUBLISH)).toNat + 60 < now.toNat) :
    readPrice acc a now s ≠ .ok r s' := by
  intro h
  obtain ⟨p, c⟩ := r
  have := (readPrice_ok hsp h).2.2.2.2.2.2.2.2.1
  omega

/-- R7c. A price account not owned by the Pyth receiver is always rejected. -/
theorem readPrice_rejects_wrong_owner {acc : AccountView} {a : UInt8} {now : UInt64} {s s' : SvmState}
    {r : UInt64 × UInt64} (hsp : 8 ≤ s.stackSp.toNat)
    (hown : s.readU64 (acc.ownerPtr + 0) ≠ PYTH_RECEIVER_W0) :
    readPrice acc a now s ≠ .ok r s' := by
  intro h
  obtain ⟨p, c⟩ := r
  exact hown (readPrice_ok hsp h).2.2.1.1

end Loanr.Proofs.Oracle
