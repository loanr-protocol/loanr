/-
  loanr proofs, part 2: source-level theorems about the program's own
  SolanaM functions in Loanr/Program.lean and Loanr/Oracle.lean.
-/
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.MathAuto
import Loanr.Program

namespace Loanr.Proofs.Source
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

instance keyIs_pure (p : Ptr) (w0 w1 w2 w3 : UInt64) : PureOp (keyIs p w0 w1 w2 w3) :=
  ⟨by unfold keyIs; exact PureOp.pureM⟩

/-- What keyIs returns, read off memory. -/
theorem keyIs_ok {p w0 w1 w2 w3 : UInt64} {b : Bool} {s s' : SvmState}
    (h : keyIs p w0 w1 w2 w3 s = .ok b s') :
    s' = s ∧ b = (s.readU64 (p + 0) == w0 && s.readU64 (p + 8) == w1 &&
                  s.readU64 (p + 16) == w2 && s.readU64 (p + 24) == w3) := by
  unfold keyIs at h
  svm_peel_all h
  exact ⟨((pure_ok_iff _ _ _ _).mp h).2, ((pure_ok_iff _ _ _ _).mp h).1⟩

/-- R6a (no admin path, dispatch). A successful run of the program's entrypoint ran
    exactly one of the six handlers, chosen by the first instruction byte 0..5.
    Every other first byte fails. There is no seventh path. -/
theorem entrypoint_only_six_handlers (input : Ptr) (s s' : SvmState)
    (h : entrypoint input s = .ok () s') :
    ∃ p : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr,
      Input.parseIxOnly input s = .ok p s ∧ p.2.2.1.len ≥ 1 ∧
      ((s.readU8 (p.2.2.1.ptr + 0) = 0 ∧ p.1 ≥ 7 ∧ handleInit p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s') ∨
       (s.readU8 (p.2.2.1.ptr + 0) = 1 ∧ p.1 ≥ 7 ∧ handleDeposit p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s') ∨
       (s.readU8 (p.2.2.1.ptr + 0) = 2 ∧ p.1 ≥ 10 ∧ handleWithdraw p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s') ∨
       (s.readU8 (p.2.2.1.ptr + 0) = 3 ∧ p.1 ≥ 10 ∧ handleBorrow p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s') ∨
       (s.readU8 (p.2.2.1.ptr + 0) = 4 ∧ p.1 ≥ 7 ∧ handleRepay p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s') ∨
       (s.readU8 (p.2.2.1.ptr + 0) = 5 ∧ p.1 ≥ 10 ∧ handleLiquidate p.2.1 p.2.2.2 p.2.2.1.ptr p.2.2.1.len s = .ok () s')) := by
  unfold entrypoint at h
  svm_peel_all h
  rename_i p hp
  refine ⟨p, hp, hg, ?_⟩
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inl ⟨by simpa using h0, hg, h⟩
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inr (Or.inl ⟨by simpa using h0, hg, h⟩)
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inr (Or.inr (Or.inl ⟨by simpa using h0, hg, h⟩))
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using h0, hg, h⟩)))
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using h0, hg, h⟩))))
  split at h
  · rename_i h0; svm_peel_step h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using h0, hg, h⟩))))
  · exact absurd h (by simp [SolanaM.fail])

/-- R6b. Any first instruction byte other than 0..5 makes the program fail. -/
theorem entrypoint_unknown_op_fails (input : Ptr) (s s' : SvmState)
    (p : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (hp : Input.parseIxOnly input s = .ok p s)
    (hop : s.readU8 (p.2.2.1.ptr + 0) > 5) :
    entrypoint input s ≠ .ok () s' := by
  intro h
  obtain ⟨q, hq, _, hcases⟩ := entrypoint_only_six_handlers input s s' h
  rw [hp] at hq
  cases hq
  have : (s.readU8 (p.2.2.1.ptr + 0)).toNat > 5 := hop
  rcases hcases with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] at this <;> simp at this

end Loanr.Proofs.Source
