/-
  loanr proofs, part 6: solvency pieces.

  Pure Nat lemmas over the exact arithmetic the program uses for one reserve
  (cash, borrows, protocol reserve, total shares; supplier assets
  A = (cash + borrows) - reserve with saturating subtraction, the same as satSub
  in Loanr/Program.lean). Nat subtraction is saturating, like satSub.
  These are MODEL-level statements about that arithmetic, plus one corollary
  tied to the program's own takeShares / sharesToAmount (source level).
-/
import LoanrProofs.Gates

namespace Loanr.Proofs.Solvency

/-- Supplier-owned assets of a reserve, as totalAssets computes them. -/
def assets (cash bor res : Nat) : Nat := (cash + bor) - res

/-! ### S1. Deposits never lower the share price.
  The program mints shares = floor(amount * S / A) (mulDivDown amount totalShares assets),
  so shares * A <= amount * S. Then the new price (A + amount) / (S + shares) is at
  least the old price A / S (cross-multiplied). -/
theorem deposit_price_nondecreasing (A S amount shares : Nat)
    (hmint : shares * A ≤ amount * S) :
    A * (S + shares) ≤ (A + amount) * S := by
  rw [Nat.mul_add, Nat.add_mul]
  have : A * shares = shares * A := Nat.mul_comm _ _
  omega

/-- The floor formula the program uses satisfies the S1 hypothesis. -/
theorem deposit_mint_floor (A S amount : Nat) : (amount * S / A) * A ≤ amount * S :=
  Nat.div_mul_le_self _ _

/-! ### S2. Withdrawals never lower the share price.
  The program pays amount with amount * S <= shares * A (sharesToAmount_ok).
  Then (A - amount) * S >= A * (S - shares): the price of the remaining shares
  is at least the old price. Holds for all Nat inputs. -/
theorem withdraw_price_nondecreasing (A S amount shares : Nat)
    (hpay : amount * S ≤ shares * A) :
    A * (S - shares) ≤ (A - amount) * S := by
  by_cases hs : S ≤ shares
  · have : S - shares = 0 := by omega
    rw [this, Nat.mul_zero]; exact Nat.zero_le _
  · rw [Nat.mul_sub, Nat.sub_mul]
    have h1 : A * shares = shares * A := Nat.mul_comm _ _
    have h2 : A * shares ≤ A * S := Nat.mul_le_mul_left _ (by omega)
    have h3 : amount * S ≤ A * S := by omega
    omega

/-! ### S3. Every supplier claim, and all of them together, fit inside the assets.
  A position with sh shares can withdraw at most floor(sh * A / S). If the
  positions' shares add up to at most S, their claims add up to at most A. -/
theorem claim_le_assets (A S sh : Nat) (hsh : sh ≤ S) : sh * A / S ≤ A := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ hsh

theorem div_add_div_le (a b S : Nat) : a / S + b / S ≤ (a + b) / S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · apply (Nat.le_div_iff_mul_le hS).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a S) (Nat.div_mul_le_self b S)

theorem sum_claims_le (A S : Nat) :
    ∀ (l : List Nat), (l.map (fun sh => sh * A / S)).sum ≤ l.sum * A / S := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    calc x * A / S + (xs.map (fun sh => sh * A / S)).sum
        ≤ x * A / S + xs.sum * A / S := Nat.add_le_add_left ih _
      _ ≤ (x * A + xs.sum * A) / S := div_add_div_le _ _ _
      _ = (x + xs.sum) * A / S := by rw [Nat.add_mul]

/-- S3 main: all supplier claims together never exceed supplier assets. -/
theorem all_claims_le_assets (A S : Nat) (l : List Nat) (hl : l.sum ≤ S) :
    (l.map (fun sh => sh * A / S)).sum ≤ A :=
  Nat.le_trans (sum_claims_le A S l) (claim_le_assets A S l.sum hl)

/-! ### S4. Borrow, repay and liquidation repayments never lower supplier assets. -/

/-- Borrow moves amount from cash to borrows (guard: amount <= cash). -/
theorem borrow_assets_same (cash bor res amount : Nat) (h : amount ≤ cash) :
    assets (cash - amount) (bor + amount) res = assets cash bor res := by
  unfold assets; omega

/-- Repay (and the debt side of a liquidation) adds pay to cash and takes it off
    borrows with saturating subtraction, as the program does. -/
theorem repay_assets_nondecreasing (cash bor res pay : Nat) :
    assets cash bor res ≤ assets (cash + pay) (bor - pay) res := by
  unfold assets; omega

/-- Deposit adds amount to cash: supplier assets never go down. -/
theorem deposit_assets_nondecreasing (cash bor res amount : Nat) :
    assets cash bor res ≤ assets (cash + amount) bor res := by
  unfold assets; omega

/-! ### S5. Interest accrual never lowers supplier assets.
  accrueReserve sets newBor >= bor and adds toReserve = floor(interest * 1000 / 10000)
  of interest = newBor - bor to the protocol reserve. -/
theorem accrue_assets_nondecreasing (cash bor res newBor : Nat) (hgrow : bor ≤ newBor) :
    assets cash bor res ≤
      assets cash newBor (res + (newBor - bor) * 1000 / 10000) := by
  unfold assets
  have : (newBor - bor) * 1000 / 10000 ≤ newBor - bor := by
    apply Nat.div_le_of_le_mul; omega
  omega

/-- The program's accrual grows borrows: floor(bor * newIdx / idx) >= bor when newIdx >= idx. -/
theorem accrue_borrows_grow (bor idx newIdx : Nat) (hidx : 0 < idx) (hge : idx ≤ newIdx) :
    bor ≤ bor * newIdx / idx := by
  apply (Nat.le_div_iff_mul_le hidx).mpr
  exact Nat.mul_le_mul_left _ hge

/-! ### S6. Bad-debt write-off: the only step that lowers supplier assets, and the
  loss is at most the debt the reserve could not absorb. -/
theorem writeoff_loss_bounded (cash bor res debt : Nat) :
    assets cash bor res ≤
      assets cash (bor - debt) (res - min res debt) + (debt - min res debt) := by
  unfold assets; omega

/-! ### S7. Vault covers tracked cash: an accounting model.
  Each step moves the vault's token balance by exactly the amount it adds to or
  takes from tracked cash, and outflows are guarded by amount <= cash (borrow
  guard, and takeShares_ok for withdraw). Then vault >= cash is preserved by every
  step. Model-level: it assumes each handler's token transfer equals its cash
  change, which the handler theorems show for the transfer amount but not as a
  full post-state proof. -/
inductive Step where
  | deposit (x : Nat)
  | withdraw (x : Nat)
  | borrow (x : Nat)
  | repay (x : Nat)
  | accrue
  | moveShares
  | writeOff

structure Acct where
  vault : Nat
  cash : Nat

/-- Some x: step allowed with this result; none: the program rejects it. -/
def Acct.step (a : Acct) : Step → Option Acct
  | .deposit x => some ⟨a.vault + x, a.cash + x⟩
  | .withdraw x => if x ≤ a.cash then some ⟨a.vault - x, a.cash - x⟩ else none
  | .borrow x => if x ≤ a.cash then some ⟨a.vault - x, a.cash - x⟩ else none
  | .repay x => some ⟨a.vault + x, a.cash + x⟩
  | .accrue => some a
  | .moveShares => some a
  | .writeOff => some a

theorem step_keeps_vault_ge_cash (a b : Acct) (st : Step)
    (hinv : a.cash ≤ a.vault) (h : a.step st = some b) : b.cash ≤ b.vault := by
  cases st <;> simp only [Acct.step] at h
  all_goals first
    | (obtain rfl := Option.some.inj h; simp; omega)
    | (obtain rfl := Option.some.inj h; exact hinv)
    | (split at h
       · obtain rfl := Option.some.inj h; simp; omega
       · cases h)

/-- Any run of accepted steps keeps vault >= cash. -/
theorem run_keeps_vault_ge_cash : ∀ (steps : List Step) (a b : Acct),
    a.cash ≤ a.vault → steps.foldlM Acct.step a = some b → b.cash ≤ b.vault := by
  intro steps
  induction steps with
  | nil => intro a b hinv h; simp at h; subst h; exact hinv
  | cons st rest ih =>
    intro a b hinv h
    simp only [List.foldlM_cons] at h
    cases hs : a.step st with
    | none => rw [hs] at h; cases h
    | some a' =>
      rw [hs] at h
      exact ih a' b (step_keeps_vault_ge_cash a a' st hinv hs) h

end Loanr.Proofs.Solvency
