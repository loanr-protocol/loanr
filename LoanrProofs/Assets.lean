/-
  loanr proofs (Dec 16 2026): the asset byte and the amount are checked by the program.
  Every successful Deposit, Repay, Borrow, Withdraw reads asset 0 or 1 and a nonzero u64 amount;
  Liquidate reads two assets, each 0 or 1, and a nonzero repay amount. This discharges the
  "asset is 0 or 1" hypothesis from the run-level solvency theorem: SolvStep2 / loanr_full_solvency2
  drop it, and solvStep2_of_solvStep shows the new step assumption follows from the old one.
-/
import LoanrProofs.SolvRun

namespace Loanr.Proofs.Assets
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
open Loanr.Proofs.SolvRun

variable {K : Type} [DecidableEq K]

/-- Every successful Deposit read asset byte 0 or 1 (checkAsset). -/
theorem handleDeposit_asset {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    s.readU8 (ix + 1) = 0 ∨ s.readU8 (ix + 1) = 1 := by
  unfold handleDeposit at h
  svm_peel_all h
  assumption

/-- Every successful Deposit had a nonzero amount in its instruction data (bytes 2..9). -/
theorem handleDeposit_amount_pos {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    s.readU64 (ix + 2) > 0 := by
  unfold handleDeposit at h
  svm_peel_all h
  assumption

/-- Every successful Repay read asset byte 0 or 1 (checkAsset). -/
theorem handleRepay_asset {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    s.readU8 (ix + 1) = 0 ∨ s.readU8 (ix + 1) = 1 := by
  unfold handleRepay at h
  svm_peel_all h
  assumption

/-- Every successful Repay had a nonzero requested amount in its instruction data (bytes 2..9). -/
theorem handleRepay_amount_pos {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    s.readU64 (ix + 2) > 0 := by
  unfold handleRepay at h
  svm_peel_all h
  assumption

/-- Every successful Borrow read asset byte 0 or 1 (checkAsset). -/
theorem handleBorrow_asset {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    s.readU8 (ix + 1) = 0 ∨ s.readU8 (ix + 1) = 1 := by
  unfold handleBorrow at h
  svm_peel_all h
  assumption

/-- Every successful Borrow had a nonzero amount in its instruction data (bytes 2..9). -/
theorem handleBorrow_amount_pos {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    s.readU64 (ix + 2) > 0 := by
  unfold handleBorrow at h
  svm_peel_all h
  assumption

/-- Every successful Withdraw read asset byte 0 or 1 (checkAsset). -/
theorem handleWithdraw_asset {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    s.readU8 (ix + 1) = 0 ∨ s.readU8 (ix + 1) = 1 := by
  unfold handleWithdraw at h
  svm_peel_all h
  assumption

/-- Every successful Withdraw had a nonzero share count in its instruction data (bytes 2..9). -/
theorem handleWithdraw_amount_pos {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    s.readU64 (ix + 2) > 0 := by
  unfold handleWithdraw at h
  svm_peel_all h
  assumption

/-- Every successful Liquidate read a debt asset and a collateral asset, each 0 or 1. -/
theorem handleLiquidate_assets {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    (s.readU8 (ix + 1) = 0 ∨ s.readU8 (ix + 1) = 1) ∧ (s.readU8 (ix + 2) = 0 ∨ s.readU8 (ix + 2) = 1) := by
  unfold handleLiquidate at h
  svm_peel_all h
  exact ⟨by assumption, by assumption⟩

/-- Every successful Liquidate had a nonzero repay amount in its instruction data (bytes 3..10). -/
theorem handleLiquidate_amount_pos {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    s.readU64 (ix + 3) > 0 := by
  unfold handleLiquidate at h
  svm_peel_all h
  assumption

/-- As DepositSolvEv, without the asset hypothesis (now proved from the program). -/
def DepositSolvEv2 (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleDeposit a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState) (shares : UInt64) (s0s : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Deposit without the asset hypothesis. -/
theorem runStep2_deposit2 {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : DepositSolvEv2 L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, shares, s0s, hPin, ⟨-, VB⟩, SB⟩ := handleDeposit_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg userTok mint vault user a amount s0 shares s0s hPin
  have ha : a = 0 ∨ a = 1 := by rw [hPin.2.2]; exact handleDeposit_asset h
  exact Or.inl ⟨EV VStep (VB ha), ES (fun L mg i T => ShareStep2 L mg i T) (SB ha)⟩

/-- The new Deposit step assumption follows from the old one (it is weaker). -/
theorem DepositSolvEv2_of_old {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : DepositSolvEv L0 mg0 i0) : DepositSolvEv2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  refine ⟨a0, progId, ix, ixLen, s, s', h, ?_⟩
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hPin
  obtain ⟨EV, ES⟩ := E v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hPin
  exact ⟨fun Q HQ => EV Q (fun _ => HQ), fun Q HQ => ES Q (fun _ => HQ)⟩

/-- As RepaySolvEv, without the asset hypothesis (now proved from the program). -/
def RepaySolvEv2 (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleRepay a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState) (u4s : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Repay without the asset hypothesis. -/
theorem runStep2_repay2 {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : RepaySolvEv2 L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, u4s, hPin, ⟨-, VB⟩, SB⟩ := handleRepay_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg payerTok mint vault payer a pay u4 u4s hPin
  have ha : a = 0 ∨ a = 1 := by rw [hPin.2.2]; exact handleRepay_asset h
  exact Or.inl ⟨EV VStep (VB ha), ES (fun L mg i T => ShareStep2 L mg i T) (SB ha)⟩

/-- The new Repay step assumption follows from the old one (it is weaker). -/
theorem RepaySolvEv2_of_old {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : RepaySolvEv L0 mg0 i0) : RepaySolvEv2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  refine ⟨a0, progId, ix, ixLen, s, s', h, ?_⟩
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hPin
  obtain ⟨EV, ES⟩ := E v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hPin
  exact ⟨fun Q HQ => EV Q (fun _ => HQ), fun Q HQ => ES Q (fun _ => HQ)⟩

/-- As BorrowSolvEv, without the asset hypothesis (now proved from the program). -/
def BorrowSolvEv2 (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleBorrow a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s1 s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Borrow without the asset hypothesis. -/
theorem runStep2_borrow2 {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : BorrowSolvEv2 L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleBorrow_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg vault mint userTok auth a amount s1 s2 s2s hPin
  have ha : a = 0 ∨ a = 1 := by rw [hPin.2]; exact handleBorrow_asset h
  exact Or.inl ⟨EV VStep (VB ha), ES (fun L mg i T => ShareStep2 L mg i T) (SB ha)⟩

/-- The new Borrow step assumption follows from the old one (it is weaker). -/
theorem BorrowSolvEv2_of_old {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : BorrowSolvEv L0 mg0 i0) : BorrowSolvEv2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  refine ⟨a0, progId, ix, ixLen, s, s', h, ?_⟩
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hPin
  obtain ⟨EV, ES⟩ := E v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hPin
  exact ⟨fun Q HQ => EV Q (fun _ => HQ), fun Q HQ => ES Q (fun _ => HQ)⟩

/-- As WithdrawSolvEv, without the asset hypothesis (now proved from the program). -/
def WithdrawSolvEv2 (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleWithdraw a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s2 s3 : SvmState) (s1s s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Withdraw without the asset hypothesis. -/
theorem runStep2_withdraw2 {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : WithdrawSolvEv2 L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, s1s, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleWithdraw_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg vault mint userTok auth a amount s2 s3 s1s s2s hPin
  have ha : a = 0 ∨ a = 1 := by rw [hPin.2]; exact handleWithdraw_asset h
  exact Or.inl ⟨EV VStep (VB ha), ES (fun L mg i T => ShareStep2 L mg i T) (SB ha)⟩

/-- The new Withdraw step assumption follows from the old one (it is weaker). -/
theorem WithdrawSolvEv2_of_old {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : WithdrawSolvEv L0 mg0 i0) : WithdrawSolvEv2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  refine ⟨a0, progId, ix, ixLen, s, s', h, ?_⟩
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hPin
  obtain ⟨EV, ES⟩ := E v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hPin
  exact ⟨fun Q HQ => EV Q (fun _ => HQ), fun Q HQ => ES Q (fun _ => HQ)⟩

/-- As LiquidateSolvEv, without the asset hypothesis (now proved from the program). -/
def LiquidateSolvEv2 (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleLiquidate a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (repayReq : UInt64) (s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp, kl]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Liquidate without the asset hypothesis. -/
theorem runStep2_liquidate2 {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : LiquidateSolvEv2 L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleLiquidate_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos liqPos tokenProg liqDTok dMint dVault liq da ca repayReq s2 s2s hPin
  obtain ⟨hda, hca⟩ := handleLiquidate_assets h
  have e1 : da = s.readU8 (ix + 1) := hPin.2.2.1
  have e2 : ca = s.readU8 (ix + 2) := hPin.2.2.2
  have hda' : da = 0 ∨ da = 1 := by rw [e1]; exact hda
  have hca' : ca = 0 ∨ ca = 1 := by rw [e2]; exact hca
  exact Or.inl ⟨EV VStep (VB hda' hca'), ES (fun L mg i T => ShareStep2 L mg i T) (SB hda' hca')⟩

/-- The new Liquidate step assumption follows from the old one (it is weaker). -/
theorem LiquidateSolvEv2_of_old {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : LiquidateSolvEv L0 mg0 i0) : LiquidateSolvEv2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  refine ⟨a0, progId, ix, ixLen, s, s', h, ?_⟩
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hPin
  obtain ⟨EV, ES⟩ := E v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hPin
  exact ⟨fun Q HQ => EV Q (fun _ _ => HQ), fun Q HQ => ES Q (fun _ _ => HQ)⟩

/-- One ledger step, as SolvStep but with the asset hypothesis discharged. -/
def SolvStep2 (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) : Prop :=
  DepositSolvEv2 L mg i ∨ RepaySolvEv2 L mg i ∨ BorrowSolvEv2 L mg i ∨ WithdrawSolvEv2 L mg i ∨
  LiquidateSolvEv2 L mg i ∨ (NoOutflow L i ∧ mg (i + 1) = mg i)

theorem runStep2_of_solvStep2 {L : Ledger K} {mg : Nat → K → UInt64} {i : Nat}
    (hE : SolvStep2 L mg i) : RunStep2 L mg i := by
  rcases hE with h | h | h | h | h | h
  · exact runStep2_deposit2 h
  · exact runStep2_repay2 h
  · exact runStep2_borrow2 h
  · exact runStep2_withdraw2 h
  · exact runStep2_liquidate2 h
  · exact Or.inr h

/-- SolvStep2 is implied by SolvStep, so loanr_full_solvency2 assumes strictly less. -/
theorem solvStep2_of_solvStep {L : Ledger K} {mg : Nat → K → UInt64} {i : Nat}
    (hE : SolvStep L mg i) : SolvStep2 L mg i := by
  rcases hE with h | h | h | h | h | h
  · exact Or.inl (DepositSolvEv2_of_old h)
  · exact Or.inr (Or.inl (RepaySolvEv2_of_old h))
  · exact Or.inr (Or.inr (Or.inl (BorrowSolvEv2_of_old h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (WithdrawSolvEv2_of_old h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LiquidateSolvEv2_of_old h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

set_option maxHeartbeats 8000000 in
/-- SR-MAIN2. loanr_full_solvency with each step given as SolvStep2: the asset-is-0-or-1 hypothesis is no longer assumed at any step; it is proved from the program (checkAsset). -/
theorem loanr_full_solvency2
    (mag : Nat → Pubkey → UInt64) (shr : Nat → K → UInt64) (mk : Nat → K → Pubkey)
    (hw0 : ∀ p, shr 0 p = 0) (n0 : Nat) (hsw : ∀ i < n0, ProgStep mag shr mk i)
    {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s')
    (hR : mag n0 (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)))
    (L : Ledger K) (mg : Nat → K → UInt64)
    (hL : InitLedgerEv L s s' a0)
    (hL0 : ∀ k (b : UInt8), (b = 0 ∨ b = 1) → L.shares 0 k b ≠ 0 →
      mk n0 k = readPubkey s' (AccountView.keyPtr a0) ∧ shr n0 k ≠ 0)
    (n : Nat) (hs : ∀ i < n, SolvStep2 L mg i) : FullSolvency L n := by
  have hz : ∀ b : UInt8, (b = 0 ∨ b = 1) → OutZero L 0 b := by
    intro b hb k _
    rcases Classical.em (L.shares 0 k b = 0) with e | e
    · exact e
    · obtain ⟨hk, hsh⟩ := hL0 k b hb e
      exact absurd (outzero_at_init_program hw0 n0 hsw hI hR k hk) hsh
  exact full_solvency_run2 L mg (initZero_of_init hI hL) hz n (fun i hi => runStep2_of_solvStep2 (hs i hi))

end Loanr.Proofs.Assets
