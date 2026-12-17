/-
  loanr proofs, part 19: frame facts for writeOffDebt and writeOffIfEmpty, source level.
-/
import LoanrProofs.WriteOff

namespace Loanr.Proofs.WriteOffFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Layout Loanr.Program Loanr.MathOps Loanr.Proofs.WriteOff

/-- 8-byte spans [p, p+8) and [q, q+8) do not overlap. -/
abbrev Apart (p q : UInt64) : Prop := p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat

/-- writeOffDebt only writes the reserve's protocol reserve and borrows for asset a and the
    position's debt in a: any other 8-byte read is unchanged. -/
theorem writeOffDebt_frame {market pos : AccountView} {a : UInt8} {s s' : SvmState}
    (h : writeOffDebt market pos a s = .ok () s') (q : UInt64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hR : (market + (ABI.accDataOffset + (reserveOff a + R_RESERVES))).toNat + 8 ≤ 2 ^ 64)
    (hB : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat + 8 ≤ 2 ^ 64)
    (hD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat + 8 ≤ 2 ^ 64)
    (aR : Apart (market + (ABI.accDataOffset + (reserveOff a + R_RESERVES))) q)
    (aB : Apart (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) q)
    (aD : Apart (pos + (ABI.accDataOffset + posDebtOff a)) q) :
    s'.readU64 q = s.readU64 q := by
  unfold writeOffDebt rd wr at h
  svm_peel_all h
  split at h
  · have hs := ((pure_ok_iff _ _ _ _).mp h).2
    subst hs; rfl
  · dsimp only at h
    unfold AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    rw [rd_wr_ne _ _ _ _ hD hq aD, rd_wr_ne _ _ _ _ hB hq aB, rd_wr_ne _ _ _ _ hR hq aR]

/-- writeOffIfEmpty either changes nothing (the position still holds shares in some
    reserve), or runs writeOffDebt for asset 0 and then asset 1. -/
theorem writeOffIfEmpty_cases {market pos : AccountView} {s s' : SvmState}
    (h : writeOffIfEmpty market pos s = .ok () s') :
    (¬ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff 0)) = 0 ∧
        s.readU64 (pos + (ABI.accDataOffset + posSharesOff 1)) = 0) ∧ s' = s) ∨
    (s.readU64 (pos + (ABI.accDataOffset + posSharesOff 0)) = 0 ∧
      s.readU64 (pos + (ABI.accDataOffset + posSharesOff 1)) = 0 ∧
      ∃ u, writeOffDebt market pos 0 s = .ok () u ∧ writeOffDebt market pos 1 u = .ok () s') := by
  unfold writeOffIfEmpty rd AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟩, u, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact Or.inr ⟨hc.1, hc.2, u, h1, h2⟩
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Or.inl ⟨hc, ((pure_ok_iff _ _ _ _).mp h).2⟩

end Loanr.Proofs.WriteOffFrame

#print axioms Loanr.Proofs.WriteOffFrame.writeOffDebt_frame
#print axioms Loanr.Proofs.WriteOffFrame.writeOffIfEmpty_cases
