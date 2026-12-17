/-
  loanr proofs, part 46: solvency gaps 3 and 6 at the source level.

  Gap 3: each of the five token-moving handlers is one share-ledger step (ShareStep2): the
  positions it was given join the book, the book stays duplicate-free, every book position
  keeps its magic set (this is the fact A2 needs: a book position never reads magic 0), and
  the book's shares keep adding up to the total. The handler facts come from the source-level
  share theorems (handleX_shares_entry / handleX_shares_same), now including the exit-magic
  facts (openOrCheck_magic, front_magic_false, liq_magic_exit).

  Gap 6: the run-level join over RunStep2 (an instruction step: VStep and ShareStep2; or an
  outside transfer in), and per handler one theorem giving both halves of its RunStep2.

  Runtime facts taken as given: bytes carry over between instructions,
  accounts an instruction was not given keep their bytes (A1), nothing outside the program
  debits a vault, two different non-duplicate accounts in one instruction have different keys.
-/
import LoanrProofs.Gap2

namespace Loanr.Proofs.Gap3
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.GlobalShares Loanr.Proofs.SolvencyGoals Loanr.Proofs.ShareKeep Loanr.Proofs.VaultRun

variable {K : Type} [DecidableEq K]

/-- Add a key to the book if it is not there yet. -/
def insK (x : K) (ps : List K) : List K := if x ∈ ps then ps else ps ++ [x]

theorem mem_insK {x p : K} {ps : List K} : p ∈ insK x ps ↔ p ∈ ps ∨ p = x := by
  unfold insK
  split
  · rename_i hx
    constructor
    · intro h; exact Or.inl h
    · rintro (h | rfl)
      · exact h
      · exact hx
  · simp [List.mem_append]

theorem insK_nodup (x : K) (ps : List K) (h : ps.Nodup) : (insK x ps).Nodup := ins_nodup x ps h

/-- Every book position has its magic set (mg is the position's magic word at each point). -/
def MagBook (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) : Prop := ∀ k ∈ L.book i, mg i k ≠ 0

/-- Gap 3 goal, strengthened: one instruction's share-ledger step. T is the list of positions
    it was given. Book update, A1 for the rest, the book stays duplicate-free, book positions
    keep their magic set, and the shares sum is kept given A3 for T (A2 now comes from MagBook). -/
def ShareStep2 (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (T : List K) : Prop :=
  (∀ k, k ∈ L.book (i + 1) ↔ k ∈ L.book i ∨ k ∈ T) ∧
  (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ∉ T → L.shares (i + 1) k b = L.shares i k b) ∧
  ((L.book i).Nodup → (L.book (i + 1)).Nodup) ∧
  (MagBook L mg i → MagBook L mg (i + 1)) ∧
  (∀ b : UInt8, (b = 0 ∨ b = 1) → (L.book i).Nodup → MagBook L mg i →
    (∀ k ∈ T, k ∉ L.book i → L.shares i k b = 0) → BookSum L i b → BookSum L (i + 1) b)

/-- GS1. One touched position kp: the ledger step from the four numbers it moves. -/
theorem link1 (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K)
    (hB : L.book (i + 1) = insK kp (L.book i))
    (hA1 : ∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b)
    (hMg : ∀ k, k ≠ kp → mg (i + 1) k = mg i k)
    (hMgX : mg (i + 1) kp ≠ 0)
    (hrel : ∀ b : UInt8, (b = 0 ∨ b = 1) → (mg i kp ≠ 0 ∨ L.shares i kp b = 0) →
      L.total (i + 1) b + L.shares i kp b = L.total i b + L.shares (i + 1) kp b) :
    ShareStep2 L mg i [kp] := by
  refine ⟨fun k => ?_, fun b hb k hk => hA1 b hb k (by simpa using hk), fun hnd => ?_, fun hM k hk => ?_, ?_⟩
  · rw [hB, mem_insK]; simp
  · rw [hB]; exact insK_nodup kp _ hnd
  · rw [hB, mem_insK] at hk
    by_cases e : k = kp
    · subst e; exact hMgX
    · rcases hk with hk | hk
      · rw [hMg k e]; exact hM k hk
      · exact absurd hk e
  · intro b hb hnd hM hA3 hinv
    unfold BookSum at *
    rw [hB]
    apply step1 hnd hinv (fun p _ hp => hA1 b hb p hp) (fun hx => hA3 kp (by simp) hx)
    apply hrel b hb
    by_cases hx : kp ∈ L.book i
    · exact Or.inl (hM kp hx)
    · exact Or.inr (hA3 kp (by simp) hx)

/-- GS2. Two touched positions kp then kl (Liquidate): the ledger step. -/
theorem link2 (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp kl : K) (hne : kp ≠ kl)
    (hB : L.book (i + 1) = insK kl (insK kp (L.book i)))
    (hA1 : ∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → k ≠ kl → L.shares (i + 1) k b = L.shares i k b)
    (hMg : ∀ k, k ≠ kp → k ≠ kl → mg (i + 1) k = mg i k)
    (hMgP : mg (i + 1) kp ≠ 0) (hMgL : mg (i + 1) kl ≠ 0)
    (hrel : ∀ b : UInt8, (b = 0 ∨ b = 1) → (mg i kl ≠ 0 ∨ L.shares i kl b = 0) →
      L.total (i + 1) b + L.shares i kp b + L.shares i kl b =
        L.total i b + L.shares (i + 1) kp b + L.shares (i + 1) kl b) :
    ShareStep2 L mg i [kp, kl] := by
  refine ⟨fun k => ?_, fun b hb k hk => hA1 b hb k (fun e => hk (by simp [e])) (fun e => hk (by simp [e])),
    fun hnd => ?_, fun hM k hk => ?_, ?_⟩
  · rw [hB, mem_insK, mem_insK]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact or_assoc
  · rw [hB]; exact insK_nodup kl _ (insK_nodup kp _ hnd)
  · rw [hB, mem_insK, mem_insK] at hk
    by_cases e1 : k = kp
    · subst e1; exact hMgP
    by_cases e2 : k = kl
    · subst e2; exact hMgL
    rcases hk with (hk | hk) | hk
    · rw [hMg k e1 e2]; exact hM k hk
    · exact absurd hk e1
    · exact absurd hk e2
  · intro b hb hnd hM hA3 hinv
    unfold BookSum at *
    rw [hB]
    have fx : kp ∉ L.book i → L.shares i kp b = 0 := fun hx => hA3 kp (by simp) hx
    have fy : kl ∉ L.book i → L.shares i kl b = 0 := fun hx => hA3 kl (by simp) hx
    have pre : mg i kl ≠ 0 ∨ L.shares i kl b = 0 := by
      by_cases hx : kl ∈ L.book i
      · exact Or.inl (hM kl hx)
      · exact Or.inr (fy hx)
    have R := hrel b hb pre
    have kT : L.shares i kp b ≤ L.total i b + L.shares (i + 1) kp b := by
      by_cases hx : kp ∈ L.book i
      · have := le_sum_of_mem (fun k => L.shares i k b) hx; omega
      · rw [fx hx]; omega
    let hm : K → Nat := fun p => if p = kp then L.shares (i + 1) kp b else L.shares i p b
    have stepA : ((insK kp (L.book i)).map hm).sum = L.total i b + L.shares (i + 1) kp b - L.shares i kp b := by
      unfold insK
      apply step1 hnd hinv (fun p _ hp => by simp [hm, hp]) fx
      simp only [hm, if_pos rfl]; omega
    unfold insK
    apply step1 (insK_nodup kp _ hnd) stepA
    · intro p hp hpl
      by_cases e : p = kp
      · subst e; simp [hm]
      · rcases mem_insK.mp hp with hp | hp
        · simp only [hm, if_neg e]; exact hA1 b hb p e hpl
        · exact absurd hp e
    · intro hy
      simp only [hm, if_neg (Ne.symm hne)]
      exact fy (fun h => hy (mem_insK.mpr (Or.inl h)))
    · simp only [hm, if_neg (Ne.symm hne)]; omega

/-- One point-to-point step of a run (gap 6 with the strengthened share step): an instruction
    of this program, or an outside transfer in (positions and magic words untouched). -/
def RunStep2 (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) : Prop :=
  (VStep (L.cash i) (L.vault i) (L.cash (i + 1)) (L.vault (i + 1)) ∧ ∃ T, ShareStep2 L mg i T) ∨
  (NoOutflow L i ∧ mg (i + 1) = mg i)

/-- GS3. Run invariant: OutZero, the shares sum, a duplicate-free book and MagBook at every point. -/
theorem run_book2 (L : Ledger K) (mg : Nat → K → UInt64) (b : UInt8) (hb : b = 0 ∨ b = 1)
    (h0 : InitZero L) (hz0 : OutZero L 0 b) :
    ∀ n : Nat, (∀ i < n, RunStep2 L mg i) →
      OutZero L n b ∧ BookSum L n b ∧ (L.book n).Nodup ∧ MagBook L mg n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hz0, ?_, ?_, ?_⟩
    · unfold BookSum; rw [h0.1, (h0.2 b hb).2.2]; rfl
    · rw [h0.1]; exact List.nodup_nil
    · intro k hk; rw [h0.1] at hk; simp at hk
  | succ m ih =>
    intro hs
    obtain ⟨z, s, nd, mb⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rcases hs m (Nat.lt_succ_self m) with ⟨-, T, hB, hA1, hN, hM, hG⟩ | ⟨⟨-, hT, hSh, hBk⟩, hmg⟩
    · refine ⟨fun k hk => ?_, hG b hb nd mb (fun k _ hk => z k hk) s, hN nd, hM mb⟩
      have h1 : k ∉ L.book m := fun h => hk ((hB k).mpr (Or.inl h))
      have h2 : k ∉ T := fun h => hk ((hB k).mpr (Or.inr h))
      rw [hA1 b hb k h2]; exact z k h1
    · refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
      · rw [hBk] at hk; rw [hSh]; exact z k hk
      · unfold BookSum at *; rw [hBk, hSh, hT]; exact s
      · rw [hBk]; exact nd
      · intro k hk; rw [hBk] at hk; rw [hmg]; exact mb k hk

/-- GS4 (gap 6, run level). FullSolvency at every point of a run of RunStep2 steps from the
    InitMarket start state, given OutZero at the start (the open project-specific assumption). -/
theorem full_solvency_run2 (L : Ledger K) (mg : Nat → K → UInt64) (h0 : InitZero L)
    (hz0 : ∀ b : UInt8, (b = 0 ∨ b = 1) → OutZero L 0 b) (n : Nat)
    (hs : ∀ i < n, RunStep2 L mg i) : FullSolvency L n := by
  intro b hb
  obtain ⟨z, s, -, -⟩ := run_book2 L mg b hb h0 (hz0 b hb) n hs
  refine ⟨s, z, ?_, fun A => ?_⟩
  · refine run_cash_le_vault L.cash L.vault b hb n (fun i hi => ?_) ?_
    · rcases hs i hi with ⟨v, -⟩ | ⟨⟨d, -⟩, -⟩
      · exact Or.inl v
      · exact Or.inr d
    · rw [(h0.2 b hb).1, (h0.2 b hb).2.1]; exact Nat.le_refl 0
  · have e : ((L.book n).map (fun k => L.shares n k b)).sum ≤ L.total n b := Nat.le_of_eq s
    have := all_claims_le_assets A (L.total n b) ((L.book n).map (fun k => L.shares n k b)) e
    simpa [List.map_map, Function.comp_def] using this

set_option maxHeartbeats 4000000 in
/-- GS-Deposit. Gap 3 for Deposit: every successful Deposit is one share-ledger step (ShareStep2) when the
    ledger reads the market's total shares, the touched position(s)' shares and magic word off the
    entry and final states, the book adds the touched position(s), and (runtime A1) positions
    the instruction was not given keep their shares and magic. -/
theorem handleDeposit_shareStep2 {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (shares : UInt64) (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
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
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, hPin, H⟩ := Loanr.Proofs.ShareKeepD.handleDeposit_shares_entry_pin h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, hPin, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => ⟨(H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).2, by
    intro L mg i kp hT hS hG hB hA1 hMg
    obtain ⟨⟨cS, cSo, cP⟩, cM⟩ := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).1
    refine link1 L mg i kp hB hA1 hMg (by rw [hG.2, cM]; decide) (fun b hb hpre => ?_)
    have A2 : s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b pos = 0 := by
      intro mz
      rcases hpre with hp | hp
      · exact absurd (hG.1.trans mz) hp
      · rw [← (hS b hb).1]; exact hp
    rw [(hT b hb).1, (hT b hb).2, (hS b hb).1, (hS b hb).2]
    by_cases hab : b = a
    · subst hab
      rcases cP with ⟨e1, -⟩ | ⟨mz, e1, -⟩
      · dsimp only [sh]; omega
      · have := A2 mz; dsimp only [sh] at this ⊢; omega
    · have eS := congrArg UInt64.toNat (cSo b hb hab)
      rcases cP with ⟨-, eo⟩ | ⟨mz, -, eo⟩
      · have := congrArg UInt64.toNat (eo b hb hab); dsimp only [sh, fld] at *; omega
      · have := congrArg UInt64.toNat (eo b hb hab); have z := A2 mz; dsimp only [sh, fld] at *
        simp only [UInt64.toNat_zero] at this; omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- GS-Withdraw. Gap 3 for Withdraw: every successful Withdraw is one share-ledger step (ShareStep2) when the
    ledger reads the market's total shares, the touched position(s)' shares and magic word off the
    entry and final states, the book adds the touched position(s), and (runtime A1) positions
    the instruction was not given keep their shares and magic. -/
theorem handleWithdraw_shareStep2 {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      KeysSame s s' market ∧ ∀ (L : Ledger K) (mg : Nat → K → UInt64) (i : Nat) (kp : K),
        (∀ b : UInt8, (b = 0 ∨ b = 1) →
          L.total i b = fld s market b R_SHARES ∧ L.total (i + 1) b = fld s' market b R_SHARES) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → L.shares i kp b = sh s b pos ∧ L.shares (i + 1) kp b = sh s' b pos) →
        (mg i kp = s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) ∧ mg (i + 1) kp = s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC))) →
        L.book (i + 1) = insK kp (L.book i) →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ≠ kp → L.shares (i + 1) k b = L.shares i k b) →
        (∀ k, k ≠ kp → mg (i + 1) k = mg i k) →
        ShareStep2 L mg i [kp]) := by
  obtain ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s1, s2, hPin, H⟩ := Loanr.Proofs.ShareKeepW.handleWithdraw_shares_entry_pin h
  exact ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s1, s2, hPin, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 => ⟨(H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16).2, by
    intro L mg i kp hT hS hG hB hA1 hMg
    obtain ⟨⟨k, h1, h2, h3, h4, h5⟩, cM⟩ := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16).1
    refine link1 L mg i kp hB hA1 hMg (by rw [hG.2, cM]; decide) (fun b hb _ => ?_)
    rw [(hT b hb).1, (hT b hb).2, (hS b hb).1, (hS b hb).2]
    by_cases hab : b = a
    · subst hab; dsimp only [sh]; omega
    · obtain ⟨e1, e2⟩ := h5 b hb hab
      have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
      dsimp only [sh, fld] at *; omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- GS-Repay. Gap 3 for Repay: every successful Repay is one share-ledger step (ShareStep2) when the
    ledger reads the market's total shares, the touched position(s)' shares and magic word off the
    entry and final states, the book adds the touched position(s), and (runtime A1) positions
    the instruction was not given keep their shares and magic. -/
theorem handleRepay_shareStep2 {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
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
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, hPin, H⟩ := Loanr.Proofs.ShareKeep.handleRepay_shares_same_pin h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, hPin, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => ⟨(H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).2, by
    intro L mg i kp hT hS hG hB hA1 hMg
    obtain ⟨SF, cM⟩ := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).1
    refine link1 L mg i kp hB hA1 hMg (by rw [hG.2, cM]; decide) (fun b hb _ => ?_)
    rw [(hT b hb).1, (hT b hb).2, (hS b hb).1, (hS b hb).2]
    obtain ⟨e1, e2⟩ := SF b hb
    have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
    dsimp only [sh, fld] at *; omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- GS-Borrow. Gap 3 for Borrow: every successful Borrow is one share-ledger step (ShareStep2) when the
    ledger reads the market's total shares, the touched position(s)' shares and magic word off the
    entry and final states, the book adds the touched position(s), and (runtime A1) positions
    the instruction was not given keep their shares and magic. -/
theorem handleBorrow_shareStep2 {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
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
  obtain ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s2, hPin, H⟩ := Loanr.Proofs.ShareKeep.handleBorrow_shares_same_pin h
  exact ⟨market, pos, tokenProg, vault, userTok, auth, mint, a, s2, hPin, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 => ⟨(H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).2, by
    intro L mg i kp hT hS hG hB hA1 hMg
    obtain ⟨SF, cM⟩ := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).1
    refine link1 L mg i kp hB hA1 hMg (by rw [hG.2, cM]; decide) (fun b hb _ => ?_)
    rw [(hT b hb).1, (hT b hb).2, (hS b hb).1, (hS b hb).2]
    obtain ⟨e1, e2⟩ := SF b hb
    have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
    dsimp only [sh, fld] at *; omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- GS-Liquidate. Gap 3 for Liquidate: every successful Liquidate is one share-ledger step (ShareStep2) when the
    ledger reads the market's total shares, the touched position(s)' shares and magic word off the
    entry and final states, the book adds the touched position(s), and (runtime A1) positions
    the instruction was not given keep their shares and magic. -/
theorem handleLiquidate_shareStep2 {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧ (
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
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, hPin, H⟩ := Loanr.Proofs.ShareLiqEntry.handleLiquidate_shares_entry_pin h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, hPin, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 => ⟨(H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22).2, by
    intro L mg i kp kl hT hS hG hSL hGL hne hB hA1 hMg
    obtain ⟨⟨k, h1, h2, h3, h4, h5⟩, cMP, cML⟩ := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22).1
    refine link2 L mg i kp kl hne hB hA1 hMg (by rw [hG.2, cMP]; decide) (by rw [hGL.2, cML]; decide) (fun b hb hpre => ?_)
    have A2 : s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b liqPos = 0 := by
      intro mz
      rcases hpre with hp | hp
      · exact absurd (hGL.1.trans mz) hp
      · rw [← (hSL b hb).1]; exact hp
    rw [(hT b hb).1, (hT b hb).2, (hS b hb).1, (hS b hb).2, (hSL b hb).1, (hSL b hb).2]
    by_cases hab : b = ca
    · subst hab
      rcases h5 with ⟨e1, -⟩ | ⟨mz, e1, -⟩
      · dsimp only [sh]; omega
      · have := A2 mz; dsimp only [sh] at this ⊢; omega
    · obtain ⟨e1, e2⟩ := h4 b hb hab
      have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
      rcases h5 with ⟨-, eo⟩ | ⟨mz, -, eo⟩
      · have := congrArg UInt64.toNat (eo b hb hab); dsimp only [sh, fld] at *; omega
      · have := congrArg UInt64.toNat (eo b hb hab); have z := A2 mz; dsimp only [sh, fld] at *
        simp only [UInt64.toNat_zero] at this; omega⟩⟩

end Loanr.Proofs.Gap3
