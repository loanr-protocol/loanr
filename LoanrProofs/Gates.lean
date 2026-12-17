/-
  loanr proofs, part 4: the borrow-limit and liquidation gates and the withdraw
  step, as source-level theorems about the program's own functions in
  Loanr/Program.lean.
-/
import LoanrProofs.Oracle

namespace Loanr.Proofs.Gates
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps Loanr.Proofs.Source

/-- R1a (borrow limit gate). If requireWithinBorrowLimit succeeds, either the position
    has no debt in either asset, or both Pyth prices passed readPrice and the
    position's debt (priced at price + confidence) is at most its borrow limit
    (collateral priced at price - confidence), as computed by positionValues. -/
theorem requireWithinBorrowLimit_ok {market pos pS pU : AccountView} {now : UInt64} {s s' : SvmState}
    (h : requireWithinBorrowLimit market pos pS pU now s = .ok () s') :
    (s.readU64 (pos + (ABI.accDataOffset + posDebtOff 0)) = 0 ∧
      s.readU64 (pos + (ABI.accDataOffset + posDebtOff 1)) = 0) ∨
    ∃ p0 k0 p1 k1 hi0 hi1 debt bl ll : UInt64, ∃ s1 s2 s3 : SvmState,
      readPrice pS 0 now s = .ok (p0, k0) s1 ∧
      readPrice pU 1 now s1 = .ok (p1, k1) s2 ∧
      hi0.toNat = p0.toNat + k0.toNat ∧ hi1.toNat = p1.toNat + k1.toNat ∧
      positionValues market pos (p0 - k0) (p1 - k1) hi0 hi1 s2 = .ok (debt, bl, ll) s3 ∧
      debt.toNat ≤ bl.toNat := by
  unfold requireWithinBorrowLimit rd at h
  svm_peel_all h
  split at h
  · rename_i hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    exact Or.inl hz
  · right
    obtain ⟨⟨p0, k0⟩, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨⟨p1, k1⟩, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    dsimp only at h
    obtain ⟨hi0, s2a, hA, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hi1, s2b, hB, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hA' := (checkedAdd64_ok_iff _ _ _ _ _).mp hA
    have hB' := (checkedAdd64_ok_iff _ _ _ _ _).mp hB
    have hA0 := hA'.2.2.1
    have hB0 := hB'.2.2.1
    rw [hB'.2.2.2, hA'.2.2.2] at h
    obtain ⟨⟨debt, bl, ll⟩, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hc := ((require_ok_iff _ _ _ _ _).mp h).1
    simp only [decide_eq_true_eq] at hc
    exact ⟨p0, k0, p1, k1, _, _, debt, bl, ll, s1, s2, s3, h1, h2, hA0, hB0, h3,
      UInt64.le_iff_toNat_le.mp hc⟩

/-- R3a (liquidation gate). If requireLiquidatable succeeds, both Pyth prices passed
    readPrice and the position's debt value is strictly above its liquidation limit,
    as computed by positionValues at those prices. -/
theorem requireLiquidatable_ok {market pos pS pU : AccountView} {now p0 p1 : UInt64} {s s' : SvmState}
    (h : requireLiquidatable market pos pS pU now s = .ok (p0, p1) s') :
    ∃ k0 k1 debt bl ll : UInt64, ∃ s1 s2 s3 : SvmState,
      readPrice pS 0 now s = .ok (p0, k0) s1 ∧
      readPrice pU 1 now s1 = .ok (p1, k1) s2 ∧
      positionValues market pos p0 p1 p0 p1 s2 = .ok (debt, bl, ll) s3 ∧
      ll.toNat < debt.toNat := by
  unfold requireLiquidatable at h
  obtain ⟨⟨q0, k0⟩, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨⟨q1, k1⟩, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  dsimp only at h
  obtain ⟨⟨debt, bl, ll⟩, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  dsimp only at h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hc := ((require_ok_iff _ _ _ _ _).mp h4).1
  have hr := ((pure_ok_iff _ _ _ _).mp h).1
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp only [decide_eq_true_eq] at hc
  exact ⟨k0, k1, debt, bl, ll, s1, s2, s3, h1, h2, h3, UInt64.lt_iff_toNat_lt.mp hc⟩

instance totalAssets_pure (m : AccountView) (a : UInt8) : PureOp (totalAssets m a) := by
  unfold totalAssets rd satSub; exact inferInstance

/-- R2a (withdraw step). If takeShares succeeds, the shares burned are positive and at
    most what the position held (read as the instruction ran), the amount paid out is
    exactly sharesToAmount of those shares, it is positive, and the reserve had that
    much cash. -/
theorem takeShares_ok {market pos : AccountView} {a : UInt8} {req amount : UInt64} {s s' : SvmState}
    (h : takeShares market pos a req s = .ok amount s') :
    ∃ shares : UInt64, ∃ s1 : SvmState,
      shares = (if req = ALL then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) ∧
      0 < shares.toNat ∧
      shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
      sharesToAmount market a shares s = .ok amount s1 ∧
      0 < amount.toNat ∧
      amount.toNat ≤ (s1.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH)))).toNat := by
  unfold takeShares rd wr at h
  svm_peel_all h
  have hs := hg
  obtain ⟨amt, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  rename_i hpos hcash
  have hr := ((pure_ok_iff _ _ _ _).mp h).1
  subst hr
  simp only [beq_iff_eq] at h1
  refine ⟨_, s1, rfl, UInt64.lt_iff_toNat_lt.mp hs.1, UInt64.le_iff_toNat_le.mp hs.2, h1,
    UInt64.lt_iff_toNat_lt.mp hpos, UInt64.le_iff_toNat_le.mp hcash⟩

/-- R2b. sharesToAmount pays at most the pro-rata value of the shares, rounded down:
    amount x totalShares <= shares x totalAssets, with both totals read from the
    reserve as the instruction ran. No shares or no supply gives 0. -/
theorem sharesToAmount_ok {market : AccountView} {a : UInt8} {shares amount : UInt64} {s s' : SvmState}
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : sharesToAmount market a shares s = .ok amount s') :
    amount = 0 ∨
    ∃ assets : UInt64,
      totalAssets market a s = .ok assets s ∧
      amount.toNat * (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES)))).toNat ≤
        shares.toNat * assets.toNat := by
  unfold sharesToAmount rd at h
  svm_peel_all h
  split at h
  · exact Or.inl ((pure_ok_iff _ _ _ _).mp h).1
  · right
    obtain ⟨assets, hA, h⟩ := bind_pureM_ok h
    unfold mulDivDown at h
    have ⟨_, _, hle, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64_lift hsp h
    exact ⟨assets, hA, hle⟩

end Loanr.Proofs.Gates
