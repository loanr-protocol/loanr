/-
  loanr proofs, part 29: the global shares sum, MODEL level.
  One reserve's share ledger: every position account's share balance, and the reserve's
  total shares. Each step is one of the share changes the handler theorems prove on the
  program's real states (D2 deposit, WD1/WF1 withdraw, L2/LF1 liquidate; Borrow, Repay,
  accrual and write-off leave shares alone). If the ledger starts empty, then after any
  sequence of steps the positions' shares add up to exactly the total, so (with S3) all
  suppliers' claims together never exceed supplier assets.
  This is pure Nat math. It is NOT yet tied to the program's states across instructions.
-/
import LoanrProofs.Solvency

namespace Loanr.Proofs.SharesSum
open Loanr.Proofs.Solvency

/-- Share balance of position i (0 if there is no such position). -/
def at? : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => at? xs n

/-- Position i's balance grows by k. -/
def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, k => (x + k) :: xs
  | x :: xs, n + 1, k => x :: addAt xs n k

/-- Position i's balance drops by k. -/
def subAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, k => (x - k) :: xs
  | x :: xs, n + 1, k => x :: subAt xs n k

theorem length_subAt : ∀ (l : List Nat) (i k : Nat), (subAt l i k).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, k => by simp [subAt, length_subAt xs n k]

theorem sum_addAt : ∀ (l : List Nat) (i k : Nat), i < l.length → (addAt l i k).sum = l.sum + k
  | [], _, _, h => by simp at h
  | x :: xs, 0, k, _ => by simp [addAt, List.sum_cons]; omega
  | x :: xs, n + 1, k, h => by
      simp only [addAt, List.sum_cons]
      have := sum_addAt xs n k (by simp at h; omega)
      omega

theorem at_le_sum : ∀ (l : List Nat) (i : Nat), at? l i ≤ l.sum
  | [], _ => by simp [at?]
  | x :: xs, 0 => by simp [at?, List.sum_cons]
  | x :: xs, n + 1 => by
      simp only [at?, List.sum_cons]
      have := at_le_sum xs n
      omega

theorem sum_subAt : ∀ (l : List Nat) (i k : Nat), k ≤ at? l i → (subAt l i k).sum + k = l.sum
  | [], _, k, h => by simp [at?] at h; subst h; rfl
  | x :: xs, 0, k, h => by simp [subAt, at?, List.sum_cons] at h ⊢; omega
  | x :: xs, n + 1, k, h => by
      simp only [subAt, at?, List.sum_cons] at h ⊢
      have := sum_subAt xs n k h
      omega

/-- One reserve's share ledger. -/
structure Book where
  pos : List Nat
  total : Nat

/-- The ledger steps the program's handlers make (see the handler theorems):
    open: a new position account starts at 0 shares;
    deposit (D2): position i and the total both grow by the minted shares;
    withdraw (WD1, WF1): position i and the total both drop by shares, shares <= held;
    move (L2, LF1): liquidation moves shares <= held from position i to position j,
      total unchanged;
    keep: Borrow, Repay, accrual and write-off do not touch shares (B1, P1, A1, W1). -/
inductive Step : Book → Book → Prop
  | open_ (b : Book) : Step b ⟨b.pos ++ [0], b.total⟩
  | deposit (b : Book) (i k : Nat) : i < b.pos.length → Step b ⟨addAt b.pos i k, b.total + k⟩
  | withdraw (b : Book) (i k : Nat) : k ≤ at? b.pos i → Step b ⟨subAt b.pos i k, b.total - k⟩
  | move (b : Book) (i j k : Nat) : k ≤ at? b.pos i → j < b.pos.length →
      Step b ⟨addAt (subAt b.pos i k) j k, b.total⟩
  | keep (b : Book) : Step b b

/-- Any number of steps. -/
inductive Run : Book → Book → Prop
  | refl (b : Book) : Run b b
  | tail {b c d : Book} : Run b c → Step c d → Run b d

/-- The invariant: the positions' shares add up to exactly the total. -/
def Inv (b : Book) : Prop := b.pos.sum = b.total

/-- G1. Every ledger step keeps the shares sum equal to the total. -/
theorem step_inv {b b' : Book} (hs : Step b b') (hi : Inv b) : Inv b' := by
  unfold Inv at *
  cases hs with
  | open_ => simp [List.sum_append]; exact hi
  | deposit i k hlt => simp only; rw [sum_addAt _ _ _ hlt]; omega
  | withdraw i k hk => simp only; have := sum_subAt _ _ _ hk; omega
  | move i j k hk hj =>
      simp only
      have h1 := sum_subAt _ _ _ hk
      rw [sum_addAt _ _ _ (by rw [length_subAt]; exact hj)]
      omega
  | keep => exact hi

/-- G2. From an empty ledger (InitMarket), any sequence of steps keeps
    sum of position shares = total shares. -/
theorem run_inv {b c : Book} (hr : Run b c) (hb : Inv b) : Inv c := by
  induction hr with
  | refl => exact hb
  | tail _ hs ih => exact step_inv hs ih

theorem init_inv : Inv ⟨[], 0⟩ := rfl

theorem run_from_init {c : Book} (hr : Run ⟨[], 0⟩ c) : c.pos.sum = c.total :=
  run_inv hr init_inv

/-- G3. With S3: after any run from an empty ledger, the claims of all positions together
    (each floor(shares x A / S)) are at most the reserve's supplier assets A. -/
theorem run_claims_le_assets {c : Book} (hr : Run ⟨[], 0⟩ c) (A : Nat) :
    (c.pos.map (fun sh => sh * A / c.total)).sum ≤ A :=
  all_claims_le_assets A c.total c.pos (Nat.le_of_eq (run_from_init hr))

end Loanr.Proofs.SharesSum

#print axioms Loanr.Proofs.SharesSum.step_inv
#print axioms Loanr.Proofs.SharesSum.run_inv
#print axioms Loanr.Proofs.SharesSum.run_claims_le_assets
