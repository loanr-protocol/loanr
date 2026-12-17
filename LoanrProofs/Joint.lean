/-
  loanr proofs, part 51: the vault-side and share-side handler theorems joined on the same
  accounts. For each of the five token-moving handlers, one theorem gives, for one set of
  accounts pinned to the instruction (each one is the cursor result at the entry state), the
  vault-key check, the vault ledger step (VStep, Gap 2 closed form) and the share ledger step
  (ShareStep2, Gap 3) together with "the market's two stored vault keys are unchanged"
  (KeysSame). Also: run-level carry of the stored vault keys, so the keys-differ fact proved at
  Init holds at the start of every later instruction (given runtime byte carry-over).
-/
import LoanrProofs.Gap3
import LoanrProofs.InitOnce

namespace Loanr.Proofs.Joint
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
open Loanr.Proofs.GlobalShares Loanr.Proofs.SolvencyGoals Loanr.Proofs.ShareKeep Loanr.Proofs.VaultRun
open Loanr.Proofs.Gap2 Loanr.Proofs.Gap3 Loanr.Proofs.Pin

variable {K : Type} [DecidableEq K]

set_option maxHeartbeats 4000000 in
/-- J-Deposit. Vault side and share side of Deposit on one set of pinned accounts, plus the stored vault keys unchanged. -/
theorem handleDeposit_joint {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState) (shares : UInt64) (s0s : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
      (VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V')) ∧
      (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0s tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        L.book (i + 1) = insK kp (L.book i) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp]) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, hP1, V⟩ := handleDeposit_vstep_closed h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hP2, S⟩ := handleDeposit_shareStep2 (K := K) h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := chain6_eq hP1.1 hP2.1
  subst e1 e2 e3 e4 e5 e6
  obtain ⟨-, p0, p1⟩ := hP1
  obtain ⟨hC, q0, q1⟩ := hP2
  subst v6 v7 w6 w7
  exact ⟨v0, v1, v2, v3, v4, v5, a0, (s.readU8 (ix + 1)), v8, v9, w8, w9, ⟨hC, rfl, rfl⟩, V, S⟩

set_option maxHeartbeats 4000000 in
/-- J-Repay. Vault side and share side of Repay on one set of pinned accounts, plus the stored vault keys unchanged. -/
theorem handleRepay_joint {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState) (u4s : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      (VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, payerTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V')) ∧
      (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4s tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        L.book (i + 1) = insK kp (L.book i) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp]) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, hP1, V⟩ := handleRepay_vstep_closed h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, hP2, S⟩ := handleRepay_shareStep2 (K := K) h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := chain6_eq hP1.1 hP2.1
  subst e1 e2 e3 e4 e5 e6
  obtain ⟨-, p0, p1⟩ := hP1
  obtain ⟨hC, q0, q1⟩ := hP2
  subst v6 v7 w6 w7
  exact ⟨v0, v1, v2, v3, v4, v5, a0, (s.readU8 (ix + 1)), v8, v9, w8, ⟨hC, rfl, rfl⟩, V, S⟩

set_option maxHeartbeats 4000000 in
/-- J-Borrow. Vault side and share side of Borrow on one set of pinned accounts, plus the stored vault keys unchanged. -/
theorem handleBorrow_joint {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s1 s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      (VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V')) ∧
      (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2s tokenProg vault userTok →
      700 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        L.book (i + 1) = insK kp (L.book i) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp]) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, hP1, V⟩ := handleBorrow_vstep_closed h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, hP2, S⟩ := handleBorrow_shareStep2 (K := K) h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := chain7_eq hP1.1 hP2.1
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨-, p0⟩ := hP1
  obtain ⟨hC, q0⟩ := hP2
  subst v7 w7
  exact ⟨v0, v1, v2, v3, v4, v5, v6, (s.readU8 (ix + 1)), v8, v9, v10, w8, ⟨hC, rfl⟩, V, S⟩

set_option maxHeartbeats 4000000 in
/-- J-Withdraw. Vault side and share side of Withdraw on one set of pinned accounts, plus the stored vault keys unchanged. -/
theorem handleWithdraw_joint {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s2 s3 : SvmState) (s1s s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      (VaultKeyOK s market vault userTok a ∧ (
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
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V')) ∧
      (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2s tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1s.stackSp.toNat → s1s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        L.book (i + 1) = insK kp (L.book i) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp]) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, hP1, V⟩ := handleWithdraw_vstep_closed h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hP2, S⟩ := handleWithdraw_shareStep2 (K := K) h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := chain7_eq hP1.1 hP2.1
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨-, p0⟩ := hP1
  obtain ⟨hC, q0⟩ := hP2
  subst v7 w7
  exact ⟨v0, v1, v2, v3, v4, v5, v6, (s.readU8 (ix + 1)), v8, v9, v10, w8, w9, ⟨hC, rfl⟩, V, S⟩

set_option maxHeartbeats 4000000 in
/-- J-Liquidate. Vault side and share side of Liquidate on one set of pinned accounts, plus the stored vault keys unchanged. -/
theorem handleLiquidate_joint {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (repayReq : UInt64) (s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
      (VaultKeyOK s market dVault liqDTok da ∧ (
      (da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
      (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat → ACC_MEM_LO.toNat ≤ liqPos.toNat →
      (liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat) →
      (dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat) →
      TransferInPre s2 tokenProg liqDTok dMint dVault liq →
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V da = (splBalance s dVault).toNat → V' da = (splBalance s' dVault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, dVault, liqDTok, Wo, liqPos] →
          OtherVaultFacts s s' market dVault Wo da bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V')) ∧
      (
      (da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
      (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat → ACC_MEM_LO.toNat ≤ liqPos.toNat →
      (liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat) →
      (dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat) →
      TransferInPre s2s tokenProg liqDTok dMint dVault liq →
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp kl : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kl b = sh s b liqPos ∧ L.shares (i + 1) kl b = sh s' b liqPos) →
        (mg i kl = s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kl = s'.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC))) →
        kp ≠ kl →
        L.book (i + 1) = insK kl (insK kp (L.book i)) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → k ≠ kl → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → k ≠ kl → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp, kl]) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, hP1, V⟩ := handleLiquidate_vstep_closed h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, hP2, S⟩ := handleLiquidate_shareStep2 (K := K) h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := chain7_eq hP1.1 hP2.1
  subst e1 e2 e3 e4 e5 e6 e7
  obtain ⟨-, p0, p1, p2⟩ := hP1
  obtain ⟨hC, q0, q1, q2⟩ := hP2
  subst v7 v8 v9 w7 w8 w9
  exact ⟨v0, v1, v2, v3, v4, v5, v6, a0, (s.readU8 (ix + 1)), (s.readU8 (ix + 2)), v10, v11, w10, ⟨hC, rfl, rfl, rfl⟩, V, S⟩


/-- J-Run. A joined handler step (both halves on the same accounts) is the run step RunStep2. -/
theorem runStep2_of_halves (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (T : List K)
    (hV : VStep (L.cash i) (L.vault i) (L.cash (i + 1)) (L.vault (i + 1))) (hS : ShareStep2 L mg i T) :
    RunStep2 L mg i := Or.inl ⟨hV, T, hS⟩

/-- K-Run1. A key sequence that every step leaves unchanged is constant. -/
theorem keys_run (key : Nat → UInt8 → Pubkey)
    (step : ∀ i, ∀ b : UInt8, (b = 0 ∨ b = 1) → key (i + 1) b = key i b) :
    ∀ i, ∀ b : UInt8, (b = 0 ∨ b = 1) → key i b = key 0 b := by
  intro i
  induction i with
  | zero => intro b _; rfl
  | succ n ih => intro b hb; rw [step n b hb, ih b hb]

/-- K-Run2. The market's two stored vault keys, read at the start of each instruction after Init:
    if they differ right after Init (InitVaults.handleInit_vaults_empty, 5th part), every
    instruction leaves them unchanged (KeysSame, proved for each handler in the joint theorems
    above), and account bytes carry over from one instruction's end to the next one's start
    (standard runtime fact), then they differ at the start of every later instruction. -/
theorem stored_keys_differ_run (st fin : Nat → SvmState) (market : AccountView)
    (h0 : readPubkey (st 0) (AccountView.dataPtr market + vaultOff 0) ≠
      readPubkey (st 0) (AccountView.dataPtr market + vaultOff 1))
    (hK : ∀ i, KeysSame (st i) (fin i) market)
    (carry : ∀ i, ∀ b : UInt8, (b = 0 ∨ b = 1) →
      readPubkey (st (i + 1)) (AccountView.dataPtr market + vaultOff b) =
        readPubkey (fin i) (AccountView.dataPtr market + vaultOff b)) :
    ∀ i, (∀ b : UInt8, (b = 0 ∨ b = 1) →
        readPubkey (st i) (AccountView.dataPtr market + vaultOff b) =
          readPubkey (st 0) (AccountView.dataPtr market + vaultOff b)) ∧
      readPubkey (st i) (AccountView.dataPtr market + vaultOff 0) ≠
        readPubkey (st i) (AccountView.dataPtr market + vaultOff 1) := by
  have R := keys_run (fun i b => readPubkey (st i) (AccountView.dataPtr market + vaultOff b))
    (fun i b hb => (carry i b hb).trans (hK i b hb))
  intro i
  refine ⟨R i, ?_⟩
  rw [R i 0 (Or.inl rfl), R i 1 (Or.inr rfl)]
  exact h0

/-- K-OV. The "stored keys differ" part of OtherVaultFacts, for any asset a and other asset bo,
    from the two stored keys differing. -/
theorem otherVault_keys_differ {s : SvmState} {market : AccountView} {a bo : UInt8}
    (ha : a = 0 ∨ a = 1) (hbo : bo = 0 ∨ bo = 1) (hne : bo ≠ a)
    (hd : readPubkey s (AccountView.dataPtr market + vaultOff 0) ≠
      readPubkey s (AccountView.dataPtr market + vaultOff 1)) :
    readPubkey s (AccountView.dataPtr market + vaultOff a) ≠
      readPubkey s (AccountView.dataPtr market + vaultOff bo) := by
  rcases ha with rfl | rfl <;> rcases hbo with rfl | rfl
  · exact absurd rfl hne
  · exact hd
  · exact Ne.symm hd
  · exact absurd rfl hne

end Loanr.Proofs.Joint
