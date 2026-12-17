/-
  loanr proofs (Dec 16 2026): final run-level solvency statement.
-/
import LoanrProofs.InitAudit
import LoanrProofs.Assets

namespace Loanr.Proofs.Final
open Loanr.Proofs.Pin
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.VaultRun Loanr.Proofs.SolvencyGoals
open Loanr.Proofs.GlobalShares Loanr.Proofs.ShareKeep Loanr.Proofs.InitOnce Loanr.Proofs.ShareKeepW
open Loanr.Proofs.LiqLinks Loanr.Proofs.InitShares Loanr.Proofs.InitRun Loanr.Proofs.Joint
open Loanr.Proofs.Gap2 Loanr.Proofs.Gap3 Loanr.Proofs.InitVaults Loanr.Proofs.InitCash
open Loanr.Proofs.SolvRun Loanr.Proofs.InitFull Loanr.Proofs.InitAudit Loanr.Proofs.Assets

variable {K : Type} [DecidableEq K]

set_option maxHeartbeats 8000000 in
/-- FINAL. The strongest run-level statement in this repo: loanr_full_solvency2 (steps as SolvStep2, asset checks proved from the program, not assumed) with the InitMarket audit attached. Conclusion: FullSolvency after n ledger steps (book shares sum to total shares, positions outside the book hold 0, cash <= vault balance in each asset, all pro-rata claims fit in supplier assets), the market was fresh before InitMarket and marked after it, every reserve accounting field was 0 after InitMarket, and the ledger started at cash 0, vault 0, total shares 0. Still assumed: the runtime and modeling facts listed in the README (memory layout, CPI behaving like SPL Token, accounts not passed in keep their bytes, no outside vault debit, ledger read off the states). -/
theorem loanr_solvency_final
    (mag : Nat → Pubkey → UInt64) (shr : Nat → K → UInt64) (mk : Nat → K → Pubkey)
    (hw0 : ∀ p, shr 0 p = 0) (n0 : Nat) (hsw : ∀ i < n0, ProgStep mag shr mk i)
    {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s')
    (hR : mag n0 (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)))
    (L : Ledger K) (mg : Nat → K → UInt64)
    (hL : InitLedgerEv L s s' a0)
    (hL0 : ∀ k (b : UInt8), (b = 0 ∨ b = 1) → L.shares 0 k b ≠ 0 →
      mk n0 k = readPubkey s' (AccountView.keyPtr a0) ∧ shr n0 k ≠ 0)
    (n : Nat) (hs : ∀ i < n, SolvStep2 L mg i) (hM : a0.toNat + 500 < 2 ^ 64) :
    FullSolvency L n ∧
    s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = 0 ∧
    s'.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧
    ∀ b : UInt8, (b = 0 ∨ b = 1) →
      fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_BORROWS = 0 ∧ fld s' a0 b R_RESERVES = 0 ∧
      fld s' a0 b R_SHARES = 0 ∧
      assets (fld s' a0 b R_CASH) (fld s' a0 b R_BORROWS) (fld s' a0 b R_RESERVES) = 0 ∧
      L.cash 0 b = 0 ∧ L.vault 0 b = 0 ∧ L.total 0 b = 0 := by
  refine ⟨loanr_full_solvency2 mag shr mk hw0 n0 hsw hI hR L mg hL hL0 n hs, handleInit_fresh hI,
    handleInit_magic hI hM, fun b hb => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := handleInit_zero_full hI hM b hb
  obtain ⟨-, Z⟩ := initZero_of_init hI hL
  obtain ⟨z1, z2, z3⟩ := Z b hb
  exact ⟨c1, c2, c3, c4, handleInit_assets_zero hI hM b hb, z1, z2, z3⟩


end Loanr.Proofs.Final
