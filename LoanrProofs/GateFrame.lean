/-
  loanr proofs, part 14: frame facts for the borrow-limit check. requireWithinBorrowLimit
  (and readPrice, positionValues inside it) only moves the stack pointer down and writes
  stack bytes; every 8-byte read at or above the entry stack pointer is unchanged.
-/
import LoanrProofs.Accrue
import LoanrProofs.Withdraw

namespace Loanr.Proofs.GateFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Accrue Loanr.Proofs.Withdraw

theorem Fr.mono {s s1 : SvmState} {k1 k2 : Nat} (h : Fr s s1 k1) (hk : k1 ≤ k2) : Fr s s1 k2 :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

theorem readPrice_fr {acc : AccountView} {a : UInt8} {now : UInt64} {r : UInt64 × UInt64} {s s' : SvmState}
    (h8 : 8 ≤ s.stackSp.toNat) (h : readPrice acc a now s = .ok r s') : Fr s s' 8 := by
  unfold readPrice at h
  svm_peel_all h
  obtain ⟨mc, u, hm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F := (mulDivDown_fr h8 hm).1
  svm_peel_all h
  have e := ((pure_ok_iff _ _ _ _).mp h).2
  subst e
  exact F

theorem sharesToAmount_fr {market : AccountView} {a : UInt8} {sh amt : UInt64} {s s' : SvmState}
    (h8 : 8 ≤ s.stackSp.toNat) (h : sharesToAmount market a sh s = .ok amt s') : Fr s s' 8 :=
  Fr.of_eq h8 (sharesToAmount_frame h)

theorem positionValues_fr {market pos : AccountView} {cp0 cp1 dp0 dp1 : UInt64}
    {r : UInt64 × UInt64 × UInt64} {s s' : SvmState}
    (h80 : 80 ≤ s.stackSp.toNat) (h : positionValues market pos cp0 cp1 dp0 dp1 s = .ok r s') :
    Fr s s' 80 := by
  unfold positionValues usdValue rd AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨c0, u1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F1 := sharesToAmount_fr (by omega) h1
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨c1, u2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F2 := F1.trans (sharesToAmount_fr (by have := F1.1; omega) h2)
  obtain ⟨v0, u3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F3 := F2.trans (mulDivDown_fr (by have := F2.1; omega) h3).1
  obtain ⟨v1, u4, h4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F4 := F3.trans (mulDivDown_fr (by have := F3.1; omega) h4).1
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨d0, u5, h5, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F5 := F4.trans (mulDivDown_fr (by have := F4.1; omega) h5).1
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨d1, u6, h6, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F6 := F5.trans (mulDivDown_fr (by have := F5.1; omega) h6).1
  obtain ⟨_, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨b0, u7, h7, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F7 := F6.trans (mulDivDown_fr (by have := F6.1; omega) h7).1
  obtain ⟨b1, u8, h8', h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F8 := F7.trans (mulDivDown_fr (by have := F7.1; omega) h8').1
  obtain ⟨l0, u9, h9, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F9 := F8.trans (mulDivDown_fr (by have := F8.1; omega) h9).1
  obtain ⟨l1, u10, h10, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F10 := F9.trans (mulDivDown_fr (by have := F9.1; omega) h10).1
  obtain ⟨_, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  have e := ((pure_ok_iff _ _ _ _).mp h).2
  subst e
  exact F10

/-- G1. The borrow-limit check only touches the stack: it moves the stack pointer down
    by at most 96 bytes and leaves every 8-byte read at or above the entry stack pointer
    unchanged (so all market and position fields). Needs 96 bytes of stack room. -/
theorem requireWithinBorrowLimit_fr {market pos pS pU : AccountView} {now : UInt64} {s s' : SvmState}
    (h96 : 96 ≤ s.stackSp.toNat) (h : requireWithinBorrowLimit market pos pS pU now s = .ok () s') :
    Fr s s' 96 := by
  unfold requireWithinBorrowLimit rd AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  split at h
  · have e := ((pure_ok_iff _ _ _ _).mp h).2
    subst e
    exact Fr.mono (Fr.refl _) (by omega)
  · obtain ⟨⟨p0, k0⟩, u1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have F1 := readPrice_fr (by omega) h1
    dsimp only at h
    obtain ⟨⟨p1, k1⟩, u2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have F2 := F1.trans (readPrice_fr (by have := F1.1; omega) h2)
    dsimp only at h
    obtain ⟨_, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    obtain ⟨⟨d, bl, ll⟩, u3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have F3 := F2.trans (positionValues_fr (by have := F2.1; omega) h3)
    dsimp only at h
    have hs := ((require_ok_iff _ _ _ _ _).mp h).2
    subst hs
    exact F3

end Loanr.Proofs.GateFrame

#print axioms Loanr.Proofs.GateFrame.requireWithinBorrowLimit_fr
