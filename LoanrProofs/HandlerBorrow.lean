/-
  loanr proofs, part 5: every successful Borrow passed the borrow-limit gate before sending tokens.
-/
import LoanrProofs.HandlerTac

namespace Loanr.Proofs.Handlers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

set_option maxHeartbeats 4000000 in
/-- R1b. Every successful Borrow passed the borrow-limit gate (after recording the new
    debt) and only then sent tokens out of the vault, in the amount borrowed. -/
theorem handleBorrow_gated {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (now amount : UInt64)
      (bump : UInt8) (s1 s2 s3 : SvmState),
      requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s3 = .ok () s' := by
  unfold handleBorrow at h
  iterate 37 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h requireWithinBorrowLimit
  obtain ⟨_, s2, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, s3, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRW, h⟩

end Loanr.Proofs.Handlers

#print axioms Loanr.Proofs.Handlers.handleBorrow_gated
