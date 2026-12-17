/-
  loanr proofs, part 47: Init runs at most once per market. handleInit succeeds only on a market
  whose magic word is 0, and every other handler's checkMarket succeeds only on a market whose
  magic is MARKET_MAGIC (which is not 0). Support for the open OutZero-at-Init assumption.
-/
import LoanrProofs.Gap3

namespace Loanr.Proofs.InitOnce
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps

set_option maxHeartbeats 4000000 in
/-- IO1. A successful checkMarket reads magic MARKET_MAGIC on the market. -/
theorem checkMarket_magic {market : AccountView} {progId : Ptr} {u : Unit} {s s' : SvmState}
    (h : checkMarket market progId s = .ok u s') :
    s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC := by
  unfold checkMarket rd AccountView.readDataU64 at h
  svm_peel_all h
  revert h
  unfold SolanaM.require
  split <;> intro h <;> simp_all

/-- IO2. MARKET_MAGIC is not 0, so a market that passes checkMarket was initialized. -/
theorem market_magic_ne_zero : MARKET_MAGIC ≠ 0 := by decide

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IO3. A successful InitMarket read magic 0 on the market at entry (re-init is refused). -/
theorem handleInit_fresh {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = 0 := by
  unfold handleInit rd AccountView.readDataU64 at h
  svm_peel_all h
  simpa using ‹_ = (0 : UInt64)›

end Loanr.Proofs.InitOnce
