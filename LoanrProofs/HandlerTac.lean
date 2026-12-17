/-
  loanr proofs, part 5 (tactic): bind peeling helper for the handler theorems. Every successful Borrow, Withdraw and
  Liquidate ran its gate (proved in Gates.lean) before moving any tokens out.
  Theorems about the program's own handleBorrow, handleWithdraw, handleLiquidate.
-/
import LoanrProofs.Gates

namespace Loanr.Proofs.Handlers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

open Lean Elab Tactic Meta in
/-- Succeeds iff hypothesis h has the form (c ... >>= f) s = _ with head constant c. -/
elab "bind_head_is " h:ident c:ident : tactic => withMainContext do
  let cn ← realizeGlobalConstNoOverloadWithInfo c
  let some ld := (← getLCtx).findFromUserName? h.getId | throwError "no hypothesis"
  let ty ← instantiateMVars ld.type
  let some (_, lhs, _) := ty.eq? | throwError "not an equation"
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  unless fn.isConstOf ``Bind.bind && args.size ≥ 5 && (args[4]!).getAppFn.isConstOf cn do
    throwError "head differs"

/-- Peel generic bind steps off h until its head is the call c. -/
macro "peel_until " c:ident " at " h:ident : tactic =>
  `(tactic| repeat (fail_if_success bind_head_is $h $c; first | (have hn := (bind_ok_iff _ _ _ _ _).mp $h; clear $h; obtain ⟨_, _, -, $h⟩ := hn) | (dsimp only at $h:ident)))

end Loanr.Proofs.Handlers
