/-
  loanr proofs, part 39: the global shares sum, source level, one instruction at a time.
  For one asset b and a book ps (a list of position accounts), SumInv says the positions'
  stored shares add up to the market's stored total shares. Each handler keeps SumInv, with
  the book growing by the position(s) it touches, under three explicitly stated assumptions:
  A1 (runtime) an instruction does not change the shares of a book position it was not given;
  A2 a position account whose magic is 0 holds 0 shares (fresh accounts are zeroed);
  A3 a position account not in the book holds 0 shares.
-/
import LoanrProofs.ShareKeep
import LoanrProofs.ShareKeepW
import LoanrProofs.ShareKeepD
import LoanrProofs.ShareLiqEntry

namespace Loanr.Proofs.GlobalShares
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.LiquidatePost Loanr.Proofs.PayoutFrame

/-- A position's stored shares in asset b, as a number. -/
abbrev sh (s : SvmState) (b : UInt8) (p : AccountView) : Nat :=
  (s.readU64 (p + (ABI.accDataOffset + posSharesOff b))).toNat

/-- The book's shares in asset b add up to the market's stored total. -/
def SumInv (s : SvmState) (market : AccountView) (ps : List AccountView) (b : UInt8) : Prop :=
  (ps.map (sh s b)).sum = fld s market b R_SHARES

/-- Add a position to the book if it is not there yet. -/
def ins (x : AccountView) (ps : List AccountView) : List AccountView :=
  if x ∈ ps then ps else ps ++ [x]

theorem sum_congr' {α : Type} (f g : α → Nat) : ∀ (ps : List α), (∀ p ∈ ps, g p = f p) →
    (ps.map g).sum = (ps.map f).sum
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h y (by simp), sum_congr' f g ys (fun p hp => h p (by simp [hp]))]

theorem sum_update {α : Type} [DecidableEq α] (f g : α → Nat) (x : α) : ∀ (ps : List α),
    ps.Nodup → x ∈ ps → (∀ p ∈ ps, p ≠ x → g p = f p) →
    (ps.map g).sum + f x = (ps.map f).sum + g x
  | [], _, hx, _ => by simp at hx
  | y :: ys, hnd, hx, h => by
    simp only [List.map_cons, List.sum_cons]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hy : y = x
    · subst hy
      rw [sum_congr' f g ys (fun p hp => h p (by simp [hp]) (fun e => hnd'.1 (e ▸ hp)))]
      omega
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e.symm hy
        · exact e
      have ih := sum_update f g x ys hnd'.2 hx' (fun p hp hne => h p (by simp [hp]) hne)
      rw [h y (by simp) hy]
      omega

theorem ins_nodup {α : Type} [DecidableEq α] (x : α) (ps : List α) (hnd : ps.Nodup) :
    (if x ∈ ps then ps else ps ++ [x]).Nodup := by
  split
  · exact hnd
  · rename_i hx
    rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    intro e
    exact hx (e ▸ ha)

/-- G1. One touched position x: the book sum moves exactly like the total. -/
theorem step1 {α : Type} [DecidableEq α] {ps : List α} {x : α} {f g : α → Nat} {T T' : Nat}
    (hnd : ps.Nodup) (hinv : (ps.map f).sum = T) (hother : ∀ p ∈ ps, p ≠ x → g p = f p)
    (hfresh : x ∉ ps → f x = 0) (hrel : T' + f x = T + g x) :
    ((if x ∈ ps then ps else ps ++ [x]).map g).sum = T' := by
  split
  · rename_i hx
    have := sum_update f g x ps hnd hx hother
    omega
  · rename_i hx
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [sum_congr' f g ps (fun p hp => hother p hp (fun e => hx (e ▸ hp)))]
    have := hfresh hx
    omega

theorem mem_ins {α : Type} [DecidableEq α] {x p : α} {ps : List α}
    (h : p ∈ (if x ∈ ps then ps else ps ++ [x])) : p ∈ ps ∨ p = x := by
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)

theorem le_sum_of_mem {α : Type} (f : α → Nat) {x : α} : ∀ {ps : List α}, x ∈ ps → f x ≤ (ps.map f).sum
  | [], hx => by simp at hx
  | y :: ys, hx => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := le_sum_of_mem f e; omega

/-- G2 (deposit, book level). -/
theorem deposit_book {s s' : SvmState} {market pos : AccountView} {a b : UInt8} {shares : UInt64}
    {ps : List AccountView} (hb : b = 0 ∨ b = 1)
    (C : fld s' market a R_SHARES = fld s market a R_SHARES + shares.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES)))) ∧
      (((s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat = (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat + shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∨
       (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat = shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = 0)))
    (hnd : ps.Nodup) (hinv : SumInv s market ps b)
    (A1 : ∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p)
    (A2 : s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b pos = 0)
    (A3 : pos ∉ ps → sh s b pos = 0) :
    SumInv s' market (ins pos ps) b := by
  obtain ⟨cS, cSo, cP⟩ := C
  unfold SumInv ins at *
  apply step1 hnd hinv A1 A3
  by_cases hab : b = a
  · subst hab
    rcases cP with ⟨e1, -⟩ | ⟨mz, e1, -⟩
    · dsimp only [sh]; omega
    · have := A2 mz; dsimp only [sh] at this ⊢; omega
  · have eS := congrArg UInt64.toNat (cSo b hb hab)
    rcases cP with ⟨-, eo⟩ | ⟨mz, -, eo⟩
    · have := congrArg UInt64.toNat (eo b hb hab); dsimp only [sh, fld] at *; omega
    · have := congrArg UInt64.toNat (eo b hb hab); have z := A2 mz; dsimp only [sh, fld] at *
      simp only [UInt64.toNat_zero] at this; omega

/-- G3 (withdraw, book level). -/
theorem withdraw_book {s s' : SvmState} {market pos : AccountView} {a b : UInt8}
    {ps : List AccountView} (hb : b = 0 ∨ b = 1)
    (C : ∃ shares : UInt64,
      shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
      shares.toNat ≤ fld s market a R_SHARES ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat = (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
      fld s' market a R_SHARES = fld s market a R_SHARES - shares.toNat ∧
      ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
        s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧ s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff b)))
    (hnd : ps.Nodup) (hinv : SumInv s market ps b)
    (A1 : ∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p)
    (A3 : pos ∉ ps → sh s b pos = 0) :
    SumInv s' market (ins pos ps) b := by
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := C
  unfold SumInv ins at *
  apply step1 hnd hinv A1 A3
  by_cases hab : b = a
  · subst hab; dsimp only [sh]; omega
  · obtain ⟨e1, e2⟩ := h5 b hb hab
    have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
    dsimp only [sh, fld] at *; omega

/-- G4 (Borrow and Repay, book level). -/
theorem keep_book {s s' : SvmState} {market pos : AccountView} {b : UInt8}
    {ps : List AccountView} (hb : b = 0 ∨ b = 1)
    (C : Loanr.Proofs.ShareKeep.ShareFieldsSame market pos s s')
    (hnd : ps.Nodup) (hinv : SumInv s market ps b)
    (A1 : ∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p)
    (A3 : pos ∉ ps → sh s b pos = 0) :
    SumInv s' market (ins pos ps) b := by
  obtain ⟨e1, e2⟩ := C b hb
  unfold SumInv ins at *
  apply step1 hnd hinv A1 A3
  have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
  dsimp only [sh, fld] at *; omega

/-- G5 (liquidate, book level): two touched positions. -/
theorem liquidate_book {s s' : SvmState} {market pos liqPos : AccountView} {ca b : UInt8}
    {ps : List AccountView} (hb : b = 0 ∨ b = 1) (hne : pos ≠ liqPos)
    (C : ∃ shares : UInt64,
        shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat = (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat - shares.toNat ∧
        fld s' market ca R_SHARES = fld s market ca R_SHARES ∧
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
          s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧ s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
        (((s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat = (s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca → s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b))) ∨
         (s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
          (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat = shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca → s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) = 0)))
    (hnd : ps.Nodup) (hinv : SumInv s market ps b)
    (A1 : ∀ p ∈ ps, p ≠ pos → p ≠ liqPos → sh s' b p = sh s b p)
    (A2 : s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b liqPos = 0)
    (A3 : pos ∉ ps → sh s b pos = 0) (A3' : liqPos ∉ ps → sh s b liqPos = 0) :
    SumInv s' market (ins liqPos (ins pos ps)) b := by
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := C
  unfold SumInv ins at *
  -- intermediate: only pos updated
  let hm : AccountView → Nat := fun p => if p = pos then sh s' b pos else sh s b p
  have hmP : hm pos = sh s' b pos := by simp [hm]
  have hmL : hm liqPos = sh s b liqPos := by simp [hm, Ne.symm hne]
  have kT : (pos ∈ ps → sh s b pos ≤ (ps.map (sh s b)).sum) := fun hp => le_sum_of_mem _ hp
  have stepA : ((if pos ∈ ps then ps else ps ++ [pos]).map hm).sum =
      fld s market b R_SHARES + sh s' b pos - sh s b pos := by
    apply step1 hnd rfl (fun p _ hp => by simp [hm, hp]) A3
    rw [hmP]
    by_cases hab : b = ca
    · subst hab
      by_cases hp : pos ∈ ps
      · have := kT hp; dsimp only [sh, fld] at *; omega
      · have := A3 hp; dsimp only [sh, fld] at *; omega
    · have := congrArg UInt64.toNat (h4 b hb hab).2; dsimp only [sh, fld] at *; omega
  apply step1 (ins_nodup pos ps hnd) stepA
  · intro p hp hpl
    by_cases hpp : p = pos
    · subst hpp; exact hmP.symm
    · rcases mem_ins hp with hp | hp
      · simp only [hm, hpp, if_false]; exact A1 p hp hpp hpl
      · exact absurd hp hpp
  · intro hl
    rw [hmL]
    apply A3'
    intro hl'
    apply hl
    split
    · exact hl'
    · exact List.mem_append_left _ hl'
  · rw [hmL]
    by_cases hab : b = ca
    · subst hab
      have kle : k.toNat ≤ sh s b pos := h1
      by_cases hp : pos ∈ ps
      · have := kT hp
        rcases h5 with ⟨e1, -⟩ | ⟨mz, e1, -⟩
        · dsimp only [sh, fld] at *; omega
        · have := A2 mz; dsimp only [sh, fld] at *; omega
      · have := A3 hp
        rcases h5 with ⟨e1, -⟩ | ⟨mz, e1, -⟩
        · dsimp only [sh, fld] at *; omega
        · have := A2 mz; dsimp only [sh, fld] at *; omega
    · have := congrArg UInt64.toNat (h4 b hb hab).1
      have := congrArg UInt64.toNat (h4 b hb hab).2
      rcases h5 with ⟨-, eo⟩ | ⟨mz, -, eo⟩
      · have := congrArg UInt64.toNat (eo b hb hab); dsimp only [sh, fld] at *; omega
      · have := congrArg UInt64.toNat (eo b hb hab); have z := A2 mz
        simp only [UInt64.toNat_zero] at *; dsimp only [sh, fld] at *; omega

set_option maxHeartbeats 4000000 in
/-- G6 Deposit (source level). Every successful Deposit keeps the global shares sum for each
    asset: if the book's shares added up to the market's total before, then afterwards the
    book (plus the position(s) this instruction touched) adds up to the new total. Assumes
    A1 (runtime: untouched book positions keep their shares), A2 (magic 0 means 0 shares) and A3
    (positions outside the book hold 0 shares), on top of the hypotheses of handleDeposit_shares_entry. -/
theorem handleDeposit_sum {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (shares : UInt64)
      (s0 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      ∀ (b : UInt8) (ps : List AccountView), (b = 0 ∨ b = 1) → ps.Nodup → SumInv s market ps b →
        (∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p) →
        (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b pos = 0) →
        (pos ∉ ps → sh s b pos = 0) → SumInv s' market (ins pos ps) b := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, H⟩ := Loanr.Proofs.ShareKeepD.handleDeposit_shares_entry h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    have C := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).1
    exact fun b ps hb hnd hinv A1 A2 A3 => deposit_book hb C hnd hinv A1 A2 A3⟩

set_option maxHeartbeats 4000000 in
/-- G7 Withdraw (source level). Every successful Withdraw keeps the global shares sum for each
    asset: if the book's shares added up to the market's total before, then afterwards the
    book (plus the position(s) this instruction touched) adds up to the new total. Assumes
    A1 (runtime: untouched book positions keep their shares) and A3
    (positions outside the book hold 0 shares), on top of the hypotheses of handleWithdraw_shares_entry. -/
theorem handleWithdraw_sum {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (s1 s2 : SvmState),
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
      ∀ (b : UInt8) (ps : List AccountView), (b = 0 ∨ b = 1) → ps.Nodup → SumInv s market ps b →
        (∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p) →
        (pos ∉ ps → sh s b pos = 0) → SumInv s' market (ins pos ps) b := by
  obtain ⟨market, pos, tokenProg, vault, userTok, a, s1, s2, H⟩ := Loanr.Proofs.ShareKeepW.handleWithdraw_shares_entry h
  exact ⟨market, pos, tokenProg, vault, userTok, a, s1, s2, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 => by
    have C := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16).1
    exact fun b ps hb hnd hinv A1 A3 => withdraw_book hb C hnd hinv A1 A3⟩

set_option maxHeartbeats 4000000 in
/-- G8 Repay (source level). Every successful Repay keeps the global shares sum for each
    asset: if the book's shares added up to the market's total before, then afterwards the
    book (plus the position(s) this instruction touched) adds up to the new total. Assumes
    A1 (runtime: untouched book positions keep their shares) and A3
    (positions outside the book hold 0 shares), on top of the hypotheses of handleRepay_shares_same. -/
theorem handleRepay_sum {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      ∀ (b : UInt8) (ps : List AccountView), (b = 0 ∨ b = 1) → ps.Nodup → SumInv s market ps b →
        (∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p) →
        (pos ∉ ps → sh s b pos = 0) → SumInv s' market (ins pos ps) b := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, H⟩ := Loanr.Proofs.ShareKeep.handleRepay_shares_same h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    have C := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).1
    exact fun b ps hb hnd hinv A1 A3 => keep_book hb C hnd hinv A1 A3⟩

set_option maxHeartbeats 4000000 in
/-- G9 Borrow (source level). Every successful Borrow keeps the global shares sum for each
    asset: if the book's shares added up to the market's total before, then afterwards the
    book (plus the position(s) this instruction touched) adds up to the new total. Assumes
    A1 (runtime: untouched book positions keep their shares) and A3
    (positions outside the book hold 0 shares), on top of the hypotheses of handleBorrow_shares_same. -/
theorem handleBorrow_sum {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (s2 : SvmState),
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
      ∀ (b : UInt8) (ps : List AccountView), (b = 0 ∨ b = 1) → ps.Nodup → SumInv s market ps b →
        (∀ p ∈ ps, p ≠ pos → sh s' b p = sh s b p) →
        (pos ∉ ps → sh s b pos = 0) → SumInv s' market (ins pos ps) b := by
  obtain ⟨market, pos, tokenProg, vault, userTok, a, s2, H⟩ := Loanr.Proofs.ShareKeep.handleBorrow_shares_same h
  exact ⟨market, pos, tokenProg, vault, userTok, a, s2, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 => by
    have C := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).1
    exact fun b ps hb hnd hinv A1 A3 => keep_book hb C hnd hinv A1 A3⟩

set_option maxHeartbeats 4000000 in
/-- G10 Liquidate (source level). Every successful Liquidate keeps the global shares sum for each
    asset: if the book's shares added up to the market's total before, then afterwards the
    book (plus the position(s) this instruction touched) adds up to the new total. Assumes
    A1 (runtime: untouched book positions keep their shares), A2 (magic 0 means 0 shares) and A3
    (positions outside the book hold 0 shares), on top of the hypotheses of handleLiquidate_shares_entry. -/
theorem handleLiquidate_sum {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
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
      ∀ (b : UInt8) (ps : List AccountView), (b = 0 ∨ b = 1) → ps.Nodup → SumInv s market ps b →
        (∀ p ∈ ps, p ≠ pos → p ≠ liqPos → sh s' b p = sh s b p) →
        (s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 → sh s b liqPos = 0) →
        (pos ∉ ps → sh s b pos = 0) → (liqPos ∉ ps → sh s b liqPos = 0) →
        SumInv s' market (ins liqPos (ins pos ps)) b := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, H⟩ := Loanr.Proofs.ShareLiqEntry.handleLiquidate_shares_entry h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 => by
    have C := (H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22).1
    exact fun b ps hb hnd hinv A1 A2 A3 A3' => liquidate_book hb (fun e => by rw [e] at x8; omega) C hnd hinv A1 A2 A3 A3'⟩

/-- G11 Base case: an empty book matches a market whose total shares are 0 (handleInit zeroes the
    whole market account; that Init step itself is not proved here). -/
theorem empty_book {s : SvmState} {market : AccountView} {b : UInt8}
    (h0 : fld s market b R_SHARES = 0) : SumInv s market [] b := by
  unfold SumInv; simp [h0]

/-- G12 Run-level chaining: if every step of a run keeps the sum invariant (each step is one of
    G6-G10, with its assumptions met) and it held at the start, it holds at the end. -/
theorem run_sum {market : AccountView} {b : UInt8} (st : Nat → SvmState) (bk : Nat → List AccountView) :
    ∀ n : Nat, (∀ i < n, SumInv (st i) market (bk i) b → SumInv (st (i+1)) market (bk (i+1)) b) →
      SumInv (st 0) market (bk 0) b → SumInv (st n) market (bk n) b := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro hs h0
    exact hs k (Nat.lt_succ_self k) (ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)) h0)

end Loanr.Proofs.GlobalShares
