/-
  loanr proofs, part 54: one end-to-end solvency theorem. It instantiates
  Gap3.full_solvency_run2 with the proved per-handler facts: the start state from
  InitVaults.handleInit_ledger_zero, OutZero at Init from InitRun.outzero_at_init_program, and
  every step from the joint handler theorems (Joint.handle*_joint) or an outside transfer in.
  Runtime facts stay labeled as assumptions: accounts an instruction is not given keep their
  bytes (frames in the step hypotheses), nothing outside debits a vault (NoOutflow steps), and
  the ledger reads the program's accounts off each step's entry and exit states.
-/
import LoanrProofs.InitRun

namespace Loanr.Proofs.SolvRun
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

variable {K : Type} [DecidableEq K]

/-- One Deposit step of the ledger run: the instruction succeeded from s to s', and for the
    accounts it reads (pinned), the hypotheses of handleDeposit_joint hold at this step's ledger
    numbers. Written in the equivalent "for every Q" form: the vault-side hypotheses hold with
    C, V, C', V' the ledger's cash and vault before and after, and the share-side hypotheses
    hold for this ledger, magic map and step (handler preconditions, ledger read off s and s',
    runtime frames for accounts not given, other-vault facts). -/
def DepositSolvEv (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleDeposit a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState) (shares : UInt64) (s0s : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Deposit. Every Deposit ledger step is a RunStep2 (vault VStep and ShareStep2), from handleDeposit_joint. -/
theorem runStep2_deposit {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : DepositSolvEv L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, shares, s0s, hPin, ⟨-, VB⟩, SB⟩ := handleDeposit_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg userTok mint vault user a amount s0 shares s0s hPin
  exact Or.inl ⟨EV VStep VB, ES (fun L mg i T => ShareStep2 L mg i T) SB⟩

/-- One Repay step of the ledger run: the instruction succeeded from s to s', and for the
    accounts it reads (pinned), the hypotheses of handleRepay_joint hold at this step's ledger
    numbers. Written in the equivalent "for every Q" form: the vault-side hypotheses hold with
    C, V, C', V' the ledger's cash and vault before and after, and the share-side hypotheses
    hold for this ledger, magic map and step (handler preconditions, ledger read off s and s',
    runtime frames for accounts not given, other-vault facts). -/
def RepaySolvEv (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleRepay a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState) (u4s : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Repay. Every Repay ledger step is a RunStep2 (vault VStep and ShareStep2), from handleRepay_joint. -/
theorem runStep2_repay {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : RepaySolvEv L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, u4s, hPin, ⟨-, VB⟩, SB⟩ := handleRepay_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg payerTok mint vault payer a pay u4 u4s hPin
  exact Or.inl ⟨EV VStep VB, ES (fun L mg i T => ShareStep2 L mg i T) SB⟩

/-- One Borrow step of the ledger run: the instruction succeeded from s to s', and for the
    accounts it reads (pinned), the hypotheses of handleBorrow_joint hold at this step's ledger
    numbers. Written in the equivalent "for every Q" form: the vault-side hypotheses hold with
    C, V, C', V' the ledger's cash and vault before and after, and the share-side hypotheses
    hold for this ledger, magic map and step (handler preconditions, ledger read off s and s',
    runtime frames for accounts not given, other-vault facts). -/
def BorrowSolvEv (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleBorrow a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s1 s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Borrow. Every Borrow ledger step is a RunStep2 (vault VStep and ShareStep2), from handleBorrow_joint. -/
theorem runStep2_borrow {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : BorrowSolvEv L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleBorrow_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg vault mint userTok auth a amount s1 s2 s2s hPin
  exact Or.inl ⟨EV VStep VB, ES (fun L mg i T => ShareStep2 L mg i T) SB⟩

/-- One Withdraw step of the ledger run: the instruction succeeded from s to s', and for the
    accounts it reads (pinned), the hypotheses of handleWithdraw_joint hold at this step's ledger
    numbers. Written in the equivalent "for every Q" form: the vault-side hypotheses hold with
    C, V, C', V' the ledger's cash and vault before and after, and the share-side hypotheses
    hold for this ledger, magic map and step (handler preconditions, ledger read off s and s',
    runtime frames for accounts not given, other-vault facts). -/
def WithdrawSolvEv (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleWithdraw a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64) (s2 s3 : SvmState) (s1s s2s : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Withdraw. Every Withdraw ledger step is a RunStep2 (vault VStep and ShareStep2), from handleWithdraw_joint. -/
theorem runStep2_withdraw {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : WithdrawSolvEv L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, s1s, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleWithdraw_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos tokenProg vault mint userTok auth a amount s2 s3 s1s s2s hPin
  exact Or.inl ⟨EV VStep VB, ES (fun L mg i T => ShareStep2 L mg i T) SB⟩

/-- One Liquidate step of the ledger run: the instruction succeeded from s to s', and for the
    accounts it reads (pinned), the hypotheses of handleLiquidate_joint hold at this step's ledger
    numbers. Written in the equivalent "for every Q" form: the vault-side hypotheses hold with
    C, V, C', V' the ledger's cash and vault before and after, and the share-side hypotheses
    hold for this ledger, magic map and step (handler preconditions, ledger read off s and s',
    runtime frames for accounts not given, other-vault facts). -/
def LiquidateSolvEv (L0 : Ledger K) (mg0 : Nat → K → UInt64) (i0 : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleLiquidate a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (repayReq : UInt64) (s2 : SvmState) (s2s : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) →
      (∀ Q : (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → (UInt8 → Nat) → Prop, (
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
      Q C V C' V') →
        Q (L0.cash i0) (L0.vault i0) (L0.cash (i0 + 1)) (L0.vault (i0 + 1))) ∧
      (∀ Q : Ledger K → (Nat → K → UInt64) → Nat → List K → Prop, (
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
      Q L mg i [kp, kl]) →
        ∃ T : List K, Q L0 mg0 i0 T)

set_option maxHeartbeats 8000000 in
/-- SR-Liquidate. Every Liquidate ledger step is a RunStep2 (vault VStep and ShareStep2), from handleLiquidate_joint. -/
theorem runStep2_liquidate {L0 : Ledger K} {mg0 : Nat → K → UInt64} {i0 : Nat}
    (hE : LiquidateSolvEv L0 mg0 i0) : RunStep2 L0 mg0 i0 := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, s2s, hPin, ⟨-, VB⟩, SB⟩ := handleLiquidate_joint (K := K) h
  obtain ⟨EV, ES⟩ := E market pos liqPos tokenProg liqDTok dMint dVault liq da ca repayReq s2 s2s hPin
  exact Or.inl ⟨EV VStep VB, ES (fun L mg i T => ShareStep2 L mg i T) SB⟩

/-- One step of the ledger run: one of the five token-moving instructions, or an outside
    transfer in that moves no cash, shares, book or magic words (NoOutflow, runtime). -/
def SolvStep (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) : Prop :=
  DepositSolvEv L mg i ∨ RepaySolvEv L mg i ∨ BorrowSolvEv L mg i ∨ WithdrawSolvEv L mg i ∨
  LiquidateSolvEv L mg i ∨ (NoOutflow L i ∧ mg (i + 1) = mg i)

theorem runStep2_of_solvStep {L : Ledger K} {mg : Nat → K → UInt64} {i : Nat}
    (hE : SolvStep L mg i) : RunStep2 L mg i := by
  rcases hE with h | h | h | h | h | h
  · exact runStep2_deposit h
  · exact runStep2_repay h
  · exact runStep2_borrow h
  · exact runStep2_withdraw h
  · exact runStep2_liquidate h
  · exact Or.inr h

/-- The ledger's start: InitMarket ran from s to s' on market a0; the book is empty and the
    ledger's cash, total shares and vault balances are read off s' (pinned Init accounts), and
    the hypotheses of handleInit_ledger_zero hold (written "for every G"). -/
def InitLedgerEv (L : Ledger K) (s s' : SvmState) (a0 : AccountView) : Prop :=
  L.book 0 = [] ∧
  ∀ (auth solVault usdcVault solMint usdcMint tokenProg : AccountView),
    Chain6 s a0 auth solVault usdcVault solMint usdcMint tokenProg →
    (∀ b : UInt8, (b = 0 ∨ b = 1) → L.cash 0 b = fld s' a0 b R_CASH ∧ L.total 0 b = fld s' a0 b R_SHARES ∧
      L.vault 0 b = (splBalance s' (if b = 0 then solVault else usdcVault)).toNat) ∧
    ∀ G : Prop, (∀ (pid : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave pid hCpi → s.cpiHandler = hCpi →
      1000 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x ∈ [a0, auth, solVault, usdcVault, solMint, usdcMint, tokenProg],
      ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat + 500 < 2 ^ 64) →
      (solVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ solVault.toNat) →
      (usdcVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ usdcVault.toNat) →
      accKey s tokenProg = splTokenProgId → G) → G

set_option maxHeartbeats 4000000 in
/-- SR-I. The ledger start from InitMarket is InitZero (handleInit_ledger_zero). -/
theorem initZero_of_init {L : Ledger K} {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s') (hE : InitLedgerEv L s s' a0) : InitZero L := by
  obtain ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, hPin, F⟩ := handleInit_ledger_zero hI
  obtain ⟨R, C⟩ := hE.2 auth solVault usdcVault solMint usdcMint tokenProg hPin
  have Z := C _ F
  refine ⟨hE.1, fun b hb => ?_⟩
  obtain ⟨z1, z2, z3, -⟩ := Z.1 b hb
  obtain ⟨r1, r2, r3⟩ := R b hb
  exact ⟨by rw [r1, z1], by rw [r3, z3], by rw [r2, z2]⟩

set_option maxHeartbeats 4000000 in
/-- SR-MAIN (end-to-end solvency of the loanr program). World run up to InitMarket: from a
    start where no position holds shares, n0 program steps (ProgStep: InitMarket, the five
    token-moving instructions with their world readings, or outside steps), then InitMarket at
    step n0 on market a0 from s to s'. Ledger run for that market from that point: InitLedgerEv
    at s', positions with ledger shares at the start are world positions pointing at a0's key
    and holding shares there, and n ledger steps (SolvStep). Then FullSolvency holds after n
    steps: the book's shares add up to the total, positions outside the book hold 0 shares,
    market cash is at most the vault balance in each asset, and every holder's pro-rata claim
    on any amount A sums to at most A. -/
theorem loanr_full_solvency
    (mag : Nat → Pubkey → UInt64) (shr : Nat → K → UInt64) (mk : Nat → K → Pubkey)
    (hw0 : ∀ p, shr 0 p = 0) (n0 : Nat) (hsw : ∀ i < n0, ProgStep mag shr mk i)
    {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s')
    (hR : mag n0 (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)))
    (L : Ledger K) (mg : Nat → K → UInt64)
    (hL : InitLedgerEv L s s' a0)
    (hL0 : ∀ k (b : UInt8), (b = 0 ∨ b = 1) → L.shares 0 k b ≠ 0 →
      mk n0 k = readPubkey s' (AccountView.keyPtr a0) ∧ shr n0 k ≠ 0)
    (n : Nat) (hs : ∀ i < n, SolvStep L mg i) : FullSolvency L n := by
  have hz : ∀ b : UInt8, (b = 0 ∨ b = 1) → OutZero L 0 b := by
    intro b hb k _
    rcases Classical.em (L.shares 0 k b = 0) with e | e
    · exact e
    · obtain ⟨hk, hsh⟩ := hL0 k b hb e
      exact absurd (outzero_at_init_program hw0 n0 hsw hI hR k hk) hsh
  exact full_solvency_run2 L mg (initZero_of_init hI hL) hz n (fun i hi => runStep2_of_solvStep (hs i hi))

end Loanr.Proofs.SolvRun
