/-
  loanr proofs, part 44: the six solvency gaps as formal Lean goals, and the run-level join.

  Run-level model. Index i is the point between instruction i-1 and instruction i
  (0 = right after InitMarket). A Ledger reads off each point, for reserve b (0 SOL, 1 USDC):
  tracked cash, the SPL balance of the market's vault, total supply shares, and each position
  account's shares (positions are named by key, of any type K). book i is the positions this
  market has touched so far.

  Gap 4 (bytes carry over between instructions) and gap 5 (nothing outside the program moves
  tokens out of a vault) are standard Solana runtime facts (only an account's owner program
  writes its data; an SPL token account owned by a PDA can only be debited with that PDA's
  signature, which only this program can give). They are taken as given,
  and they are built into this model: one ledger index serves both the end of instruction i-1
  and the start of instruction i (gap 4), and the only steps between instructions are outside
  transfers INTO a vault (Donate) (gap 5). They are written out as RuntimeCarry and NoOutflow
  below so the assumption is visible.
-/
import LoanrProofs.InitVaults
import LoanrProofs.GlobalShares
import LoanrProofs.VaultRun

namespace Loanr.Proofs.SolvencyGoals
open LeanSVM LeanSVM.Verify
open Loanr.Params Loanr.Layout Loanr.Program
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.VaultRun Loanr.Proofs.GlobalShares

/-- The numbers the solvency statement is about, at every point of a run. -/
structure Ledger (K : Type) where
  cash : Nat → UInt8 → Nat
  vault : Nat → UInt8 → Nat
  total : Nat → UInt8 → Nat
  shares : Nat → K → UInt8 → Nat
  book : Nat → List K

variable {K : Type}

/-- The book's shares add up to the total (the global shares sum). -/
def BookSum (L : Ledger K) (i : Nat) (b : UInt8) : Prop :=
  ((L.book i).map (fun k => L.shares i k b)).sum = L.total i b

/-- Every position of this market outside the book holds 0 shares (run-level A3; with
    WBook below it also gives A2 for every position an instruction can touch). -/
def OutZero (L : Ledger K) (i : Nat) (b : UInt8) : Prop :=
  ∀ k, k ∉ L.book i → L.shares i k b = 0

/-! ## Gap 4 and gap 5: standard runtime facts, as explicit hypotheses -/

/-- Gap 4 goal (runtime, given). The state instruction i ends in and the state instruction
    i+1 starts in agree on every number the ledger reads: market cash and total shares, vault
    balances, position shares. In lean-svm each instruction is its own state with its own
    account addresses, so this cannot be proved inside lean-svm; it is the runtime's
    account persistence. -/
def RuntimeCarry (endCash startCash endVault startVault : UInt8 → Nat)
    (endTotal startTotal : UInt8 → Nat) (endSh startSh : K → UInt8 → Nat) : Prop :=
  endCash = startCash ∧ endVault = startVault ∧ endTotal = startTotal ∧ endSh = startSh

/-- Gap 5 goal (runtime, given). Between two instructions of this program, a vault balance
    can only go up (someone sends tokens in); it never goes down, and cash, total shares and
    position shares do not move. -/
def NoOutflow (L : Ledger K) (i : Nat) : Prop :=
  Donate (L.cash i) (L.vault i) (L.cash (i + 1)) (L.vault (i + 1)) ∧
  L.total (i + 1) = L.total i ∧ L.shares (i + 1) = L.shares i ∧ L.book (i + 1) = L.book i

/-! ## Gap 1: vaults empty at Init (proved: InitVaults.handleInit_vaults_empty) -/

/-- Gap 1 goal: the ledger start state. -/
def InitZero (L : Ledger K) : Prop :=
  L.book 0 = [] ∧ ∀ b : UInt8, (b = 0 ∨ b = 1) →
    L.cash 0 b = 0 ∧ L.vault 0 b = 0 ∧ L.total 0 b = 0

/-! ## Gap 2: the other asset's vault is not one of the instruction's accounts -/

/-- Gap 2 goal, the address part: the other asset's vault Wo is a different account from
    every account the instruction touches. -/
def OtherVaultDistinct (market pos vault userTok Wo : AccountView) : Prop :=
  Wo ≠ market ∧ Wo ≠ pos ∧ Wo ≠ vault ∧ Wo ≠ userTok

/-- Runtime account layout (standard): two different accounts in one instruction's input
    are 500+ bytes apart (each serialized account takes 88 header bytes, its data and 10 KiB
    of realloc room). The handler theorems already assume this for the accounts they name. -/
def LayoutApart (accts : List AccountView) : Prop :=
  ∀ x ∈ accts, ∀ y ∈ accts, x ≠ y → (x.toNat + 500 ≤ y.toNat ∨ y.toNat + 500 ≤ x.toNat)

/-- GP2a (proved). With the runtime layout fact, OtherVaultDistinct gives exactly the four
    apartness hypotheses the *_vstep_framed bridges need for Wo. -/
theorem otherVault_apart {market pos vault userTok Wo : AccountView}
    (hL : LayoutApart [market, pos, vault, userTok, Wo])
    (hD : OtherVaultDistinct market pos vault userTok Wo) :
    (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) ∧
    (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) ∧
    (Wo.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ Wo.toNat) ∧
    (Wo.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ Wo.toNat) := by
  obtain ⟨d1, d2, d3, d4⟩ := hD
  exact ⟨hL Wo (by simp) market (by simp) d1, hL Wo (by simp) pos (by simp) d2,
    hL Wo (by simp) vault (by simp) d3, hL Wo (by simp) userTok (by simp) d4⟩

/-! ## Gap 3: A1, A2, A3 across a run -/

/-- One instruction's obligations on the share side (what gap 3 must deliver from the
    handler theorems G6-G10). T is the list of positions the instruction was given.
    A1: positions it was not given keep their shares. The book grows by T. And the handler
    keeps the shares sum whenever every touched position outside the book holds 0 shares
    (A3; A2 follows for those positions from OutZero). -/
def ShareStep (L : Ledger K) (i : Nat) (T : List K) : Prop :=
  (∀ k, k ∈ L.book (i + 1) ↔ k ∈ L.book i ∨ k ∈ T) ∧
  (∀ b : UInt8, (b = 0 ∨ b = 1) → ∀ k, k ∉ T → L.shares (i + 1) k b = L.shares i k b) ∧
  (∀ b : UInt8, (b = 0 ∨ b = 1) → (∀ k ∈ T, k ∉ L.book i → L.shares i k b = 0) →
    BookSum L i b → BookSum L (i + 1) b)

/-- One point-to-point step of a run: an instruction of this program (vault ledger VStep,
    share side ShareStep) or an outside transfer in (NoOutflow). -/
def RunStep (L : Ledger K) (i : Nat) : Prop :=
  (VStep (L.cash i) (L.vault i) (L.cash (i + 1)) (L.vault (i + 1)) ∧ ∃ T, ShareStep L i T) ∨
  NoOutflow L i

/-- GP3a (proved, run level). Every step keeps OutZero: a position outside the new book was
    outside the old book and not touched, so its shares did not move. -/
theorem runStep_outZero {L : Ledger K} {i : Nat} (hs : RunStep L i) (b : UInt8) (hb : b = 0 ∨ b = 1)
    (hz : OutZero L i b) : OutZero L (i + 1) b := by
  intro k hk
  rcases hs with ⟨-, T, hB, hA1, -⟩ | ⟨-, -, hSh, hBk⟩
  · have h1 : k ∉ L.book i := fun h => hk ((hB k).mpr (Or.inl h))
    have h2 : k ∉ T := fun h => hk ((hB k).mpr (Or.inr h))
    rw [hA1 b hb k h2]; exact hz k h1
  · rw [hBk] at hk; rw [hSh]; exact hz k hk

/-- GP3b (proved, run level). Every step keeps the shares sum, given OutZero before it
    (this discharges the A3 hypothesis of the share step from the run invariant). -/
theorem runStep_bookSum {L : Ledger K} {i : Nat} (hs : RunStep L i) (b : UInt8) (hb : b = 0 ∨ b = 1)
    (hz : OutZero L i b) (hi : BookSum L i b) : BookSum L (i + 1) b := by
  rcases hs with ⟨-, T, -, -, hG⟩ | ⟨-, hT, hSh, hBk⟩
  · exact hG b hb (fun k _ hk => hz k hk) hi
  · unfold BookSum at *; rw [hBk, hSh, hT]; exact hi

/-- GP3c (proved, run level). From the start state, OutZero and the shares sum hold at
    every point of a run of RunSteps. -/
theorem run_book (L : Ledger K) (b : UInt8) (hb : b = 0 ∨ b = 1)
    (h0 : InitZero L) (hz0 : OutZero L 0 b) :
    ∀ n : Nat, (∀ i < n, RunStep L i) → OutZero L n b ∧ BookSum L n b := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hz0, ?_⟩
    unfold BookSum; rw [h0.1, (h0.2 b hb).2.2]; rfl
  | succ m ih =>
    intro hs
    obtain ⟨z, s⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have st := hs m (Nat.lt_succ_self m)
    exact ⟨runStep_outZero st b hb z, runStep_bookSum st b hb z s⟩

/-! ## Gap 6: full solvency across all handlers (the join) -/

/-- Gap 6 goal: at point n, for each asset, the book's shares add up to the total shares,
    every position of this market outside the book holds 0 shares, tracked cash is fully
    backed by the vault's real balance, and all suppliers' claims together (each
    floor(shares x A / total)) fit inside any supplier-asset figure A, in particular the
    reserve's cash + borrows - protocol reserve. -/
def FullSolvency (L : Ledger K) (n : Nat) : Prop :=
  ∀ b : UInt8, (b = 0 ∨ b = 1) →
    BookSum L n b ∧ OutZero L n b ∧ L.cash n b ≤ L.vault n b ∧
    ∀ A : Nat, ((L.book n).map (fun k => L.shares n k b * A / L.total n b)).sum ≤ A

/-- GP6 (proved, run level). The join: from the InitMarket start state and a run in which
    every step is an instruction step (vault VStep plus ShareStep) or an outside transfer in,
    FullSolvency holds at every point. -/
theorem full_solvency_run (L : Ledger K) (h0 : InitZero L)
    (hz0 : ∀ b : UInt8, (b = 0 ∨ b = 1) → OutZero L 0 b) (n : Nat)
    (hs : ∀ i < n, RunStep L i) : FullSolvency L n := by
  intro b hb
  obtain ⟨z, s⟩ := run_book L b hb h0 (hz0 b hb) n hs
  refine ⟨s, z, ?_, fun A => ?_⟩
  · refine run_cash_le_vault L.cash L.vault b hb n (fun i hi => ?_) ?_
    · rcases hs i hi with ⟨v, -⟩ | ⟨d, -⟩
      · exact Or.inl v
      · exact Or.inr d
    · rw [(h0.2 b hb).1, (h0.2 b hb).2.1]; exact Nat.le_refl 0
  · have e : ((L.book n).map (fun k => L.shares n k b)).sum ≤ L.total n b := Nat.le_of_eq s
    have := all_claims_le_assets A (L.total n b) ((L.book n).map (fun k => L.shares n k b)) e
    simpa [List.map_map, Function.comp_def] using this

/-- GP6b (proved). With no outside transfers at all, the vault balance equals tracked cash
    exactly at every point. -/
theorem vault_eq_cash_run (L : Ledger K) (h0 : InitZero L) (n : Nat)
    (hs : ∀ i < n, VStep (L.cash i) (L.vault i) (L.cash (i + 1)) (L.vault (i + 1))) :
    ∀ b : UInt8, (b = 0 ∨ b = 1) → L.vault n b = L.cash n b :=
  run_vault_eq_cash L.cash L.vault (fun b hb => ⟨(h0.2 b hb).1, (h0.2 b hb).2.1⟩) n hs

end Loanr.Proofs.SolvencyGoals
