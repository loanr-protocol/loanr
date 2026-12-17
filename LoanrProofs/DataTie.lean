/-
  loanr proofs (Dec 16 2026): what the vault-movement theorems VM1-VM5 say about the
  amounts. Repay never pulls more than the payer asked for or more than the refreshed debt;
  Withdraw pays exactly the value of the requested shares (at most the shares held, at most cash).
-/
import LoanrProofs.VMDeposit
import LoanrProofs.VMRepay
import LoanrProofs.VMBorrow
import LoanrProofs.VMWithdraw
import LoanrProofs.VMLiquidate

namespace Loanr.Proofs.DataTie
open Loanr.Proofs.Pin
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.VaultRun Loanr.Proofs.Gates Loanr.Proofs.VMRepay Loanr.Proofs.VMWithdraw

/-- min(req, debt) is at most req and at most debt (the Repay pay rule). -/
theorem pay_le_req_debt (req debt : UInt64) :
    (if req ≥ debt then debt else req).toNat ≤ req.toNat ∧ (if req ≥ debt then debt else req).toNat ≤ debt.toNat := by
  by_cases hc : req ≥ debt
  · rw [if_pos hc]; exact ⟨UInt64.le_iff_toNat_le.mp hc, Nat.le_refl _⟩
  · rw [if_neg hc]
    have : req.toNat < debt.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hc); exact this
    exact ⟨Nat.le_refl _, Nat.le_of_lt this⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM2b (Repay, bounded). As VM2, with the pay rule spelled out: the amount that moves into the vault and tracked cash is at most the u64 amount in the instruction data and at most the position's refreshed debt. -/
theorem handleRepay_pay_bounded {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      (pay.toNat ≤ (s.readU64 (ix + 2)).toNat ∧ pay.toNat ≤ (u4.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat) ∧ (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + pay.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + pay.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
        splMint s' payerTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, ⟨req, debt, hr, hd, hp⟩, R⟩ := handleRepay_vault_move h
  refine ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, ?_, R⟩
  rw [hp, ← hr, ← hd]
  exact pay_le_req_debt req debt

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM4b (Withdraw, payout of the request). As VM4, with takeShares unfolded (Gates.takeShares_ok): the shares burned are the u64 in the instruction data (or all held shares for u64 max), more than 0 and at most the shares held, and the amount that leaves the vault is sharesToAmount of exactly those shares, more than 0 and at most reserve cash. -/
theorem handleWithdraw_payout_of_request {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      (∃ (u6 s1 : SvmState) (shares : UInt64), shares = (if s.readU64 (ix + 2) = ALL then u6.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else s.readU64 (ix + 2)) ∧ 0 < shares.toNat ∧ shares.toNat ≤ (u6.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧ sharesToAmount market a shares u6 = .ok amount s1 ∧ 0 < amount.toNat ∧ amount.toNat ≤ (s1.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH)))).toNat) ∧ (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, ⟨u6, hTS⟩, R⟩ := handleWithdraw_vault_move h
  obtain ⟨sh, s1, e1, e2, e3, e4, e5, e6⟩ := takeShares_ok hTS
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, ⟨u6, s1, sh, e1, e2, e3, e4, e5, e6⟩, R⟩

end Loanr.Proofs.DataTie
