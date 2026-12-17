/-
  loanr proofs, part 10: the program's Borrow handler end state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Borrow
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

/-- Core: the three bookkeeping writes of Borrow, read back. -/
theorem borrow_core (t : SvmState) (cA bA rA dA : UInt64) (M P c e : Nat) (amount : UInt64)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hc : c + 24 ≤ 400) (he : e + 8 ≤ 400)
    (hdisj : P + 400 ≤ M ∨ M + 400 ≤ P)
    (hcA : cA.toNat = M + c) (hbA : bA.toNat = M + c + 8) (hrA : rA.toNat = M + c + 16)
    (hdA : dA.toNat = P + e)
    (hle : amount ≤ t.readU64 cA)
    (n1 : (t.readU64 dA).toNat + amount.toNat < 2 ^ 64)
    (n2 : ((t.writeU64 dA (t.readU64 dA + amount)).readU64 bA).toNat + amount.toNat < 2 ^ 64) :
    let t1 := t.writeU64 dA (t.readU64 dA + amount)
    let t2 := t1.writeU64 bA (t1.readU64 bA + amount)
    let s1 := t2.writeU64 cA (t.readU64 cA - amount)
    (s1.readU64 dA).toNat = (t.readU64 dA).toNat + amount.toNat ∧
    (s1.readU64 bA).toNat = (t.readU64 bA).toNat + amount.toNat ∧
    (s1.readU64 cA).toNat = (t.readU64 cA).toNat - amount.toNat ∧
    s1.readU64 rA = t.readU64 rA := by
  intro t1 t2 s1
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (u : SvmState) w, (u.writeU64 p w).readU64 q = u.readU64 q :=
    fun p q hp hq hd u w => rd_wr_ne u p q w hp hq hd
  have e1 : t1.readU64 bA = t.readU64 bA := nd dA bA (by omega) (by omega) (by omega) t _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((t2.writeU64 cA _).readU64 dA).toNat = _
    rw [nd cA dA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 bA _).readU64 dA).toNat = _
    rw [nd bA dA (by omega) (by omega) (by omega), readU64_writeU64_same', u64_add_toNat_noWrap n1]
  · show ((t2.writeU64 cA _).readU64 bA).toNat = _
    rw [nd cA bA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 bA _).readU64 bA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap n2, e1]
  · show ((t2.writeU64 cA _).readU64 cA).toNat = _
    rw [readU64_writeU64_same', UInt64.toNat_sub_of_le _ _ hle]
  · show (t2.writeU64 cA _).readU64 rA = _
    rw [nd cA rA (by omega) (by omega) (by omega)]
    show (t1.writeU64 bA _).readU64 rA = _
    rw [nd bA rA (by omega) (by omega) (by omega), nd dA rA (by omega) (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
/-- B1 (source level, exact). Every successful Borrow, from the state t where it reads
    the reserve's cash: amount <= cash, then exactly three writes give state s1
    (debt := debt + amount, borrows := borrows + amount, no overflow; cash := cash - amount),
    then the borrow-limit gate runs on s1, then the signed transfer of amount out of the
    vault is the last step. -/
theorem handleBorrow_end_state {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8)
      (now amount : UInt64) (bump : UInt8) (t s1 s2 s3 : SvmState),
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (t.readU64 D + amount)
      let t2 := t1.writeU64 B (t1.readU64 B + amount)
      amount ≤ t.readU64 C ∧
      (t.readU64 D).toNat + amount.toNat < 2 ^ 64 ∧
      (t1.readU64 B).toNat + amount.toNat < 2 ^ 64 ∧
      s1 = t2.writeU64 C (t.readU64 C - amount) ∧
      requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s3 = .ok () s' := by
  unfold handleBorrow at h
  iterate 28 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h rd
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨hle, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨_, s2, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, s3, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, of_decide_eq_true hle, n1, n2, rfl, hRW, h⟩

set_option maxHeartbeats 4000000 in
/-- B2 (source level). Every successful Borrow, read back on the state s1 right before
    the borrow-limit gate: the position's debt and the reserve's borrows each grow by
    exactly amount, cash drops by exactly amount (amount <= cash), the protocol reserve
    is unchanged, and so supplier assets (cash + borrows - reserve) are unchanged.
    Layout hypotheses as in W1. Not covered: that the gate and the outgoing transfer
    leave these fields alone. -/
theorem handleBorrow_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos : AccountView) (a : UInt8) (amount : UInt64) (t s1 : SvmState),
      (∃ (pS pU : AccountView) (now : UInt64) (s2 : SvmState),
        requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2) ∧
      ((a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat =
        (t.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat + amount.toNat ∧
      fld s1 market a R_BORROWS = fld t market a R_BORROWS + amount.toNat ∧
      fld s1 market a R_CASH = fld t market a R_CASH - amount.toNat ∧
      fld s1 market a R_RESERVES = fld t market a R_RESERVES ∧
      assets (fld s1 market a R_CASH) (fld s1 market a R_BORROWS) (fld s1 market a R_RESERVES) =
        assets (fld t market a R_CASH) (fld t market a R_BORROWS) (fld t market a R_RESERVES)) := by
  obtain ⟨market, pos, pS, pU, _, _, _, _, _, a, now, amount, _, t, s1, s2, _, hle, n1, n2, hs, hRW, -⟩ :=
    handleBorrow_end_state h
  refine ⟨market, pos, a, amount, t, s1, ⟨pS, pU, now, s2, hRW⟩, ?_⟩
  intro ha hM hP hdisj
  subst hs
  rcases ha with rfl | rfl
  · have core := borrow_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 88 amount (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 208 (by decide) (by omega)])
        (by rw [addr_eq _ _ 216 (by decide) (by omega)])
        (by rw [addr_eq _ _ 224 (by decide) (by omega)])
        (by rw [addr_eq _ _ 176 (by decide) (by omega)]) hle n1 n2
    obtain ⟨k1, k2, k3, k4⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], by unfold fld; rw [k4], ?_⟩
    unfold fld
    rw [k2, k3, k4]
    exact borrow_assets_same _ _ _ _ (UInt64.le_iff_toNat_le.mp hle)
  · have core := borrow_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 104 amount (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 256 (by decide) (by omega)])
        (by rw [addr_eq _ _ 264 (by decide) (by omega)])
        (by rw [addr_eq _ _ 272 (by decide) (by omega)])
        (by rw [addr_eq _ _ 192 (by decide) (by omega)]) hle n1 n2
    obtain ⟨k1, k2, k3, k4⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], by unfold fld; rw [k4], ?_⟩
    unfold fld
    rw [k2, k3, k4]
    exact borrow_assets_same _ _ _ _ (UInt64.le_iff_toNat_le.mp hle)

end Loanr.Proofs.Borrow

#print axioms Loanr.Proofs.Borrow.handleBorrow_end_state
#print axioms Loanr.Proofs.Borrow.handleBorrow_fields
