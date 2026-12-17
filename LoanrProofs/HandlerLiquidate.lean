/-
  loanr proofs, part 5: every successful Liquidate passed the liquidation gate.
-/
import LoanrProofs.HandlerTac

namespace Loanr.Proofs.Handlers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

set_option maxHeartbeats 4000000 in
/-- R3b. Every successful Liquidate passed the liquidation gate: the position's debt
    was strictly above its liquidation limit at fresh Pyth prices. -/
theorem handleLiquidate_gated {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU : AccountView) (now p0 p1 : UInt64) (s1 s2 : SvmState),
      requireLiquidatable market pos pS pU now s1 = .ok (p0, p1) s2 := by
  unfold handleLiquidate at h
  iterate 32 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h requireLiquidatable
  obtain ⟨⟨p0, p1⟩, _, hL, -⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, hL⟩

end Loanr.Proofs.Handlers

#print axioms Loanr.Proofs.Handlers.handleLiquidate_gated
