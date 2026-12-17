/-
  loanr proofs, part 53: OutZero at Init tied to the program's handlers. A run is a list of
  steps; each step is one of the program's six instructions (with the world numbers read off its
  entry and exit states) or an outside step that changes none of them. From the handler link
  theorems (InitShares, LiqLinks, ShareKeep, ShareKeepW) and handleInit_fresh: when InitMarket
  runs on a market, no position whose stored market key is that market's key holds shares.
  Runtime facts used (labeled, as before): accounts an instruction is not given keep their
  bytes (TouchStep frames), and the world reads a market by its account key.
-/
import LoanrProofs.InitShares

namespace Loanr.Proofs.InitRun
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
open Loanr.Proofs.LiqLinks Loanr.Proofs.InitShares

variable {P : Type}

/-- World readings for one handler step from s to s' on market account m, touching the
    positions ps (each a world position paired with its account). The market's magic before
    and after is read off s and s' under its key; other markets and untouched positions do
    not change (runtime: accounts not given keep their bytes); a touched position's stored
    market key after the step is read off s'. -/
def TouchStep (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat)
    (s s' : SvmState) (m : AccountView) (ps : List (P × AccountView)) : Prop :=
  mag i (readPubkey s' (AccountView.keyPtr m)) = s.readU64 (m + (ABI.accDataOffset + M_MAGIC)) ∧
  mag (i + 1) (readPubkey s' (AccountView.keyPtr m)) = s'.readU64 (m + (ABI.accDataOffset + M_MAGIC)) ∧
  (∀ k, k ≠ readPubkey s' (AccountView.keyPtr m) → mag (i + 1) k = mag i k) ∧
  (∀ q, (∀ x ∈ ps, x.1 ≠ q) → shr (i + 1) q = shr i q ∧ mk (i + 1) q = mk i q) ∧
  (∀ x ∈ ps, mk (i + 1) x.1 = readPubkey s' (AccountView.dataPtr x.2 + P_MARKET))

/-- The two step conditions of the Init run argument (IS-RUN keepM and touch) at step i. -/
def StepOK (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  (∀ k, mag i k ≠ 0 → mag (i + 1) k ≠ 0) ∧
  (∀ p, shr (i + 1) p ≠ 0 → (shr (i + 1) p = shr i p ∧ mk (i + 1) p = mk i p) ∨ mag (i + 1) (mk (i + 1) p) ≠ 0)

/-- IR-T. A handler step whose market passed checkMarket, kept its magic, and left every
    touched position pointing at the market meets the step conditions. -/
theorem stepOK_of_touch {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey}
    {i : Nat} {s s' : SvmState} {m : AccountView} {ps : List (P × AccountView)}
    (hT : TouchStep mag shr mk i s s' m ps)
    (hmag : s.readU64 (m + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC)
    (hkeep : s'.readU64 (m + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (m + (ABI.accDataOffset + M_MAGIC)))
    (hl : ∀ x ∈ ps, readPubkey s' (AccountView.dataPtr x.2 + P_MARKET) = readPubkey s' (AccountView.keyPtr m)) :
    StepOK mag shr mk i := by
  obtain ⟨-, t2, t3, t4, t5⟩ := hT
  have live : mag (i + 1) (readPubkey s' (AccountView.keyPtr m)) ≠ 0 := by
    rw [t2, hkeep, hmag]; exact market_magic_ne_zero
  refine ⟨fun k hk => ?_, fun p hp => ?_⟩
  · rcases Classical.em (k = readPubkey s' (AccountView.keyPtr m)) with e | e
    · rw [e]; exact live
    · rw [t3 k e]; exact hk
  · rcases Classical.em (∃ x ∈ ps, x.1 = p) with e | e
    · right
      obtain ⟨x, hx, rfl⟩ := e
      rw [t5 x hx, hl x hx]; exact live
    · left
      exact t4 p (fun x hx hxp => e ⟨x, hx, hxp⟩)

/-- One InitMarket step on market a0 with its world readings. -/
def InitEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleInit a0 progId ix ixLen s = .ok () s' ∧
    mag i (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) ∧
    (∀ k, k ≠ readPubkey s' (AccountView.keyPtr a0) → mag (i + 1) k = mag i k) ∧
    (∀ q, shr (i + 1) q = shr i q ∧ mk (i + 1) q = mk i q)

/-- IR-I. Every InitMarket step meets the step conditions: Init needs magic 0 at entry
    (handleInit_fresh), so no live market is re-initialized, and it touches no position. -/
theorem stepOK_init {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : InitEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, t1, t3, t4⟩ := hE
  have z := handleInit_fresh h
  refine ⟨fun k hk => ?_, fun p _ => Or.inl (t4 p)⟩
  rcases Classical.em (k = readPubkey s' (AccountView.keyPtr a0)) with e | e
  · rw [e, t1, z] at hk; exact absurd rfl hk
  · rw [t3 k e]; exact hk

/-- An outside step (another program, a token transfer in): no market magic, position shares
    or stored keys of this program change (runtime). -/
def QuietEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  mag (i + 1) = mag i ∧ shr (i + 1) = shr i ∧ mk (i + 1) = mk i

theorem stepOK_quiet {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : QuietEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨e1, e2, e3⟩ := hE
  refine ⟨fun k hk => by rw [e1]; exact hk, fun p _ => Or.inl ⟨by rw [e2], by rw [e3]⟩⟩

/-- One Repay step of a run, with its world readings: the instruction succeeded from s to s',
    and for the accounts it reads (pinned), the handler preconditions hold and the world numbers
    are read off s and s' (TouchStep). -/
def RepayEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleRepay a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) →
      (∃ p : P, TouchStep mag shr mk i s s' market [(p, pos)]) ∧
      ∀ G : Prop, (
      
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat → G) → G

set_option maxHeartbeats 8000000 in
/-- IR-Repay. Every Repay step meets the Init run argument's step conditions. -/
theorem stepOK_repay {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : RepayEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, hPin, hMg, F⟩ := handleRepay_links_pin h
  obtain ⟨⟨p, T⟩, C⟩ := E market pos tokenProg payerTok mint vault payer a u4 hPin
  have L := C _ F
  exact stepOK_of_touch T hMg L.1 (by intro x hx; simp at hx; subst hx; exact L.2.2)

/-- One Borrow step of a run, with its world readings: the instruction succeeded from s to s',
    and for the accounts it reads (pinned), the handler preconditions hold and the world numbers
    are read off s and s' (TouchStep). -/
def BorrowEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleBorrow a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∃ p : P, TouchStep mag shr mk i s s' market [(p, pos)]) ∧
      ∀ G : Prop, (
      
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      700 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat → G) → G

set_option maxHeartbeats 8000000 in
/-- IR-Borrow. Every Borrow step meets the Init run argument's step conditions. -/
theorem stepOK_borrow {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : BorrowEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s2, hPin, hMg, F⟩ := handleBorrow_links_pin h
  obtain ⟨⟨p, T⟩, C⟩ := E market pos tokenProg vault userTok auth mint a s2 hPin
  have L := C _ F
  exact stepOK_of_touch T hMg L.1 (by intro x hx; simp at hx; subst hx; exact L.2.2)

/-- One Withdraw step of a run, with its world readings: the instruction succeeded from s to s',
    and for the accounts it reads (pinned), the handler preconditions hold and the world numbers
    are read off s and s' (TouchStep). -/
def WithdrawEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleWithdraw a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) →
      (∃ p : P, TouchStep mag shr mk i s s' market [(p, pos)]) ∧
      ∀ G : Prop, (
      
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat → G) → G

set_option maxHeartbeats 8000000 in
/-- IR-Withdraw. Every Withdraw step meets the Init run argument's step conditions. -/
theorem stepOK_withdraw {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : WithdrawEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s1, s2, hPin, hMg, F⟩ := handleWithdraw_links_pin h
  obtain ⟨⟨p, T⟩, C⟩ := E market pos tokenProg vault userTok auth mint a s1 s2 hPin
  have L := C _ F
  exact stepOK_of_touch T hMg L.1 (by intro x hx; simp at hx; subst hx; exact L.2.2)

/-- One Deposit step of a run, with its world readings: the instruction succeeded from s to s',
    and for the accounts it reads (pinned), the handler preconditions hold and the world numbers
    are read off s and s' (TouchStep). -/
def DepositEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleDeposit a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) →
      (∃ p : P, TouchStep mag shr mk i s s' market [(p, pos)]) ∧
      ∀ G : Prop, (
      
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat → G) → G

set_option maxHeartbeats 8000000 in
/-- IR-Deposit. Every Deposit step meets the Init run argument's step conditions. -/
theorem stepOK_deposit {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : DepositEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, s0, hPin, F⟩ := handleDeposit_links_pin h
  obtain ⟨m', hc, hMg⟩ := handleDeposit_market_magic h
  have e := cur_eq hPin.1.1 hc
  subst e
  obtain ⟨⟨p, T⟩, C⟩ := E market pos tokenProg userTok mint vault user a s0 hPin
  have L := C _ F
  exact stepOK_of_touch T hMg L.1 (by intro x hx; simp at hx; subst hx; exact L.2)

/-- One Liquidate step of a run, with its world readings: the instruction succeeded from s to s',
    and for the accounts it reads (pinned), the handler preconditions hold and the world numbers
    are read off s and s' (TouchStep). -/
def LiquidateEv (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  ∃ (a0 : AccountView) (progId ix ixLen : UInt64) (s s' : SvmState), handleLiquidate a0 progId ix ixLen s = .ok () s' ∧
    ∀ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) →
      (∃ p q : P, TouchStep mag shr mk i s s' market [(p, pos), (q, liqPos)]) ∧
      ∀ G : Prop, (
      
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
      s.stackSp.toNat ≤ liqPos.toNat → G) → G

set_option maxHeartbeats 8000000 in
/-- IR-Liquidate. Every Liquidate step meets the Init run argument's step conditions. -/
theorem stepOK_liquidate {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : LiquidateEv mag shr mk i) : StepOK mag shr mk i := by
  obtain ⟨a0, progId, ix, ixLen, s, s', h, E⟩ := hE
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, hPin, F⟩ := handleLiquidate_links_pin h
  obtain ⟨m', hc, hMg⟩ := handleLiquidate_market_magic h
  have e := cur_eq hPin.1.1 hc
  subst e
  obtain ⟨⟨p, q, T⟩, C⟩ := E market pos liqPos tokenProg liqDTok dMint dVault liq da ca s2 hPin
  have L := C _ F
  refine stepOK_of_touch T hMg L.1 (fun x hx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · subst hx; exact L.2.1
  · subst hx; exact L.2.2

/-- One step of a run of this program. -/
def ProgStep (mag : Nat → Pubkey → UInt64) (shr : Nat → P → UInt64) (mk : Nat → P → Pubkey) (i : Nat) : Prop :=
  InitEv mag shr mk i ∨ RepayEv mag shr mk i ∨ BorrowEv mag shr mk i ∨ WithdrawEv mag shr mk i ∨
  DepositEv mag shr mk i ∨ LiquidateEv mag shr mk i ∨ QuietEv mag shr mk i

theorem stepOK_prog {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey} {i : Nat}
    (hE : ProgStep mag shr mk i) : StepOK mag shr mk i := by
  rcases hE with h | h | h | h | h | h | h
  · exact stepOK_init h
  · exact stepOK_repay h
  · exact stepOK_borrow h
  · exact stepOK_withdraw h
  · exact stepOK_deposit h
  · exact stepOK_liquidate h
  · exact stepOK_quiet h

/-- IR-RUN. Over a run of program steps from a start where no position holds shares, at every
    point up to n a position with shares points at a market with nonzero magic. -/
theorem live_run {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey}
    (h0 : ∀ p, shr 0 p = 0) (n : Nat) (hs : ∀ i < n, ProgStep mag shr mk i) :
    ∀ i, i ≤ n → ∀ p, shr i p ≠ 0 → mag i (mk i p) ≠ 0 := by
  intro i
  induction i with
  | zero => intro _ p hp; exact absurd (h0 p) hp
  | succ i ih =>
    intro hi p hp
    have S := stepOK_prog (hs i (by omega))
    rcases S.2 p hp with ⟨e1, e2⟩ | h
    · rw [e2]; exact S.1 _ (ih (by omega) p (by rw [← e1]; exact hp))
    · exact h

/-- IR-INIT (OutZero at Init, tied to the handlers). In any run of this program's instructions
    (and outside steps) from a start where no position holds shares: when InitMarket runs at
    step n on market account a0 (entry s, exit s', world reads a0's magic under its key), every
    position whose stored market key is a0's key holds 0 shares at step n. -/
theorem outzero_at_init_program {mag : Nat → Pubkey → UInt64} {shr : Nat → P → UInt64} {mk : Nat → P → Pubkey}
    (h0 : ∀ p, shr 0 p = 0) (n : Nat) (hs : ∀ i < n, ProgStep mag shr mk i)
    {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s')
    (hR : mag n (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC))) :
    ∀ p, mk n p = readPubkey s' (AccountView.keyPtr a0) → shr n p = 0 := by
  intro p hp
  rcases Classical.em (shr n p = 0) with e | e
  · exact e
  · have L := live_run h0 n hs n (Nat.le_refl n) p e
    rw [hp, hR, handleInit_fresh hI] at L
    exact absurd rfl L

end Loanr.Proofs.InitRun
