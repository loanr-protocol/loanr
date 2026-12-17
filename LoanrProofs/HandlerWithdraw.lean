/-
  loanr proofs, part 5: every successful Withdraw went through takeShares and the borrow-limit gate before sending tokens.
-/
import LoanrProofs.HandlerTac

namespace Loanr.Proofs.Handlers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

set_option maxHeartbeats 4000000 in
/-- R2c. Every successful Withdraw burned shares through takeShares (which pays at most
    the shares' value and never more than the position held), then passed the
    borrow-limit gate, and only then sent exactly that amount out of the vault. -/
theorem handleWithdraw_gated {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (req now amount : UInt64)
      (bump : UInt8) (s1 s2 s3 s4 s5 : SvmState),
      takeShares market pos a req s1 = .ok amount s2 ∧
      requireWithinBorrowLimit market pos pS pU now s3 = .ok () s4 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s5 = .ok () s' := by
  unfold handleWithdraw at h
  iterate 26 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h takeShares
  obtain ⟨_, _, hT, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  bind_head_is h requireWithinBorrowLimit
  obtain ⟨⟨⟩, _, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, _, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, hRW, h⟩

end Loanr.Proofs.Handlers

#print axioms Loanr.Proofs.Handlers.handleWithdraw_gated
