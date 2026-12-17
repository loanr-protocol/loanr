/-
  loanr proofs, part 50: pinning the accounts a handler reads, so two theorems about the same
  instruction talk about the same accounts. Each account comes from AccountView.nextCursor at
  the entry state, which is a function of that state, so two pins agree.
-/
import Loanr.Program

namespace Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify
open Loanr.Layout

/-- y is the account the cursor at x points to, at state s. -/
abbrev Cur (s : SvmState) (x y : AccountView) : Prop := AccountView.nextCursor x s = .ok y s

theorem cur_eq {s : SvmState} {x y y' : AccountView} (h1 : Cur s x y) (h2 : Cur s x y') : y = y' := by
  unfold Cur at h1 h2
  rw [h1] at h2
  cases h2
  rfl

/-- The first six accounts after a0 (Deposit, Repay). -/
abbrev Chain6 (s : SvmState) (a0 c1 c2 c3 c4 c5 c6 : AccountView) : Prop :=
  Cur s a0 c1 ∧ Cur s c1 c2 ∧ Cur s c2 c3 ∧ Cur s c3 c4 ∧ Cur s c4 c5 ∧ Cur s c5 c6

/-- The first seven accounts after a0 (Withdraw, Borrow, Liquidate). -/
abbrev Chain7 (s : SvmState) (a0 c1 c2 c3 c4 c5 c6 c7 : AccountView) : Prop :=
  Cur s a0 c1 ∧ Cur s c1 c2 ∧ Cur s c2 c3 ∧ Cur s c3 c4 ∧ Cur s c4 c5 ∧ Cur s c5 c6 ∧ Cur s c6 c7

theorem chain6_eq {s : SvmState} {a0 c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 : AccountView}
    (h : Chain6 s a0 c1 c2 c3 c4 c5 c6) (g : Chain6 s a0 d1 d2 d3 d4 d5 d6) :
    c1 = d1 ∧ c2 = d2 ∧ c3 = d3 ∧ c4 = d4 ∧ c5 = d5 ∧ c6 = d6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  have e1 := cur_eq h1 g1; subst e1
  have e2 := cur_eq h2 g2; subst e2
  have e3 := cur_eq h3 g3; subst e3
  have e4 := cur_eq h4 g4; subst e4
  have e5 := cur_eq h5 g5; subst e5
  have e6 := cur_eq h6 g6; subst e6
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chain7_eq {s : SvmState} {a0 c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 d5 d6 d7 : AccountView}
    (h : Chain7 s a0 c1 c2 c3 c4 c5 c6 c7) (g : Chain7 s a0 d1 d2 d3 d4 d5 d6 d7) :
    c1 = d1 ∧ c2 = d2 ∧ c3 = d3 ∧ c4 = d4 ∧ c5 = d5 ∧ c6 = d6 ∧ c7 = d7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  have e1 := cur_eq h1 g1; subst e1
  have e2 := cur_eq h2 g2; subst e2
  have e3 := cur_eq h3 g3; subst e3
  have e4 := cur_eq h4 g4; subst e4
  have e5 := cur_eq h5 g5; subst e5
  have e6 := cur_eq h6 g6; subst e6
  have e7 := cur_eq h7 g7; subst e7
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The market's two stored vault keys are the same at s and s'. -/
def KeysSame (s s' : SvmState) (market : AccountView) : Prop :=
  ∀ b : UInt8, (b = 0 ∨ b = 1) →
    readPubkey s' (AccountView.dataPtr market + vaultOff b) = readPubkey s (AccountView.dataPtr market + vaultOff b)


/-- Address of word j of stored vault key b. -/
theorem key_addr {market : AccountView} (hM : market.toNat + 500 < 2 ^ 64) (b : UInt8) (hb : b = 0 ∨ b = 1)
    (j : UInt64) (hj : j.toNat ≤ 24) :
    ∃ n : Nat, 144 ≤ n ∧ n ≤ 200 ∧ (AccountView.dataPtr market + vaultOff b + j).toNat = market.toNat + n := by
  rcases hb with rfl | rfl
  · refine ⟨144 + j.toNat, by omega, by omega, ?_⟩
    have e : (AccountView.dataPtr market + vaultOff 0).toNat = market.toNat + 144 := by
      simp only [AccountView.dataPtr, vaultOff, ABI.accDataOffset]
      rw [show (if ((0:UInt8) == 0) = true then M_SOL_VAULT else M_USDC_VAULT) = (56 : UInt64) by decide]
      rw [UInt64.toNat_add, UInt64.toNat_add]
      simp only [UInt64.reduceToNat]
      omega
    rw [UInt64.toNat_add, e]; omega
  · refine ⟨176 + j.toNat, by omega, by omega, ?_⟩
    have e : (AccountView.dataPtr market + vaultOff 1).toNat = market.toNat + 176 := by
      simp only [AccountView.dataPtr, vaultOff, ABI.accDataOffset]
      rw [show (if ((1:UInt8) == 0) = true then M_SOL_VAULT else M_USDC_VAULT) = (88 : UInt64) by decide]
      rw [UInt64.toNat_add, UInt64.toNat_add]
      simp only [UInt64.reduceToNat]
      omega
    rw [UInt64.toNat_add, e]; omega

/-- Stored vault keys are unchanged when every word in the key range is. -/
theorem keysSame_of {s s' : SvmState} {market : AccountView} (hM : market.toNat + 500 < 2 ^ 64)
    (H : ∀ (q : UInt64) (n : Nat), 144 ≤ n ∧ n ≤ 200 → q.toNat = market.toNat + n → s'.readU64 q = s.readU64 q) :
    KeysSame s s' market := by
  intro b hb
  have w : ∀ j : UInt64, j.toNat ≤ 24 →
      s'.readU64 (AccountView.dataPtr market + vaultOff b + j) = s.readU64 (AccountView.dataPtr market + vaultOff b + j) := by
    intro j hj
    obtain ⟨n, h1, h2, e⟩ := key_addr hM b hb j hj
    exact H _ n ⟨h1, h2⟩ e
  have w0 := w 0 (by decide)
  rw [UInt64.add_zero] at w0
  simp only [readPubkey]
  rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

/-- A pubkey read is unchanged when each of its four words is. -/
theorem pk_frame {s s' : SvmState} {p : UInt64}
    (H : ∀ j : UInt64, j.toNat ≤ 24 → s'.readU64 (p + j) = s.readU64 (p + j)) :
    readPubkey s' p = readPubkey s p := by
  have w0 := H 0 (by decide)
  rw [UInt64.add_zero] at w0
  simp only [readPubkey]
  rw [w0, H 8 (by decide), H 16 (by decide), H 24 (by decide)]

/-- Word j of a position's stored market key. -/
theorem pm_addr {pos : AccountView} (hP : pos.toNat + 500 < 2 ^ 64) (j : UInt64) (hj : j.toNat ≤ 24) :
    (AccountView.dataPtr pos + P_MARKET + j).toNat = pos.toNat + (128 + j.toNat) := by
  simp only [AccountView.dataPtr, ABI.accDataOffset, P_MARKET]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

/-- Word j of an account's key. -/
theorem key_addr8 {m : AccountView} (hM : m.toNat + 500 < 2 ^ 64) (j : UInt64) (hj : j.toNat ≤ 24) :
    (AccountView.keyPtr m + j).toNat = m.toNat + (8 + j.toNat) := by
  simp only [AccountView.keyPtr, ABI.accKeyOffset]
  rw [UInt64.toNat_add, UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

theorem pos_dom {j : Nat} (hj : j ≤ 24) : 128 + j = 88 ∨ 128 + j = 160 ∨ 128 + j = 168 ∨ (128 ≤ 128 + j ∧ 128 + j ≤ 152) := by
  omega

theorem key_dom {j : Nat} (hj : j ≤ 24) : 8 + j = 232 ∨ 8 + j = 280 ∨ (144 ≤ 8 + j ∧ 8 + j ≤ 200) ∨ (8 ≤ 8 + j ∧ 8 + j ≤ 96) := by
  omega

end Loanr.Proofs.Pin
