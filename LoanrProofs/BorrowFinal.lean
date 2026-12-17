/-
  loanr proofs, part 17: Borrow end state on the handler's FINAL state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Borrow
import LoanrProofs.PayoutFrame

namespace Loanr.Proofs.BorrowFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Borrow Loanr.Proofs.PayoutFrame

set_option maxHeartbeats 4000000 in
/-- B3 (source level, exact, linked). As B1, but the borrow-limit check's output state s2
    is exactly the state the signed transfer starts from (the bump read changes nothing). -/
theorem handleBorrow_final {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8)
      (now amount : UInt64) (bump : UInt8) (t s1 s2 : SvmState),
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
        AUTH_TAG (AccountView.keyPtr market) bump s2 = .ok () s' := by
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
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, of_decide_eq_true hle, n1, n2, rfl, hRW, h⟩

set_option maxHeartbeats 4000000 in
/-- B4 (source level, FINAL state). Every successful Borrow, read on the handler's final
    state s' against the state t where it read cash: the position's debt and the
    reserve's borrows each grow by exactly amount, cash drops by exactly amount
    (amount <= cash), the protocol reserve is unchanged, and supplier assets are
    unchanged. The borrow-limit check and the signed transfer out are proven not to touch
    these fields. Hypotheses: layout as in W1 plus market and position in account memory
    (address >= ACC_MEM_LO) and 500+ bytes from the vault and user token accounts; at the
    bookkeeping state, 544+ bytes of stack room and the stack below account memory; at the
    transfer, lean-svm's SPL Token CPI preconditions (TransferPre). -/
theorem handleBorrow_final_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (amount : UInt64) (t s1 s2 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferPre s2 tokenProg vault userTok →
      (s'.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat =
        (t.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat + amount.toNat ∧
      fld s' market a R_BORROWS = fld t market a R_BORROWS + amount.toNat ∧
      fld s' market a R_CASH = fld t market a R_CASH - amount.toNat ∧
      fld s' market a R_RESERVES = fld t market a R_RESERVES ∧
      assets (fld s' market a R_CASH) (fld s' market a R_BORROWS) (fld s' market a R_RESERVES) =
        assets (fld t market a R_CASH) (fld t market a R_BORROWS) (fld t market a R_RESERVES) := by
  obtain ⟨market, pos, _, _, tokenProg, vault, _, userTok, _, a, _, amount, _, t, s1, s2,
    hle, n1, n2, hs, hRW, hT⟩ := handleBorrow_final h
  refine ⟨market, pos, tokenProg, vault, userTok, a, amount, t, s1, s2, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hUM hVP hUP hSp hSpHi hPre
  subst hs
  rcases ha with rfl | rfl
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 88 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) hC hB hR hD hle n1 n2
    obtain ⟨k1, k2, k3, k4⟩ := core
    have pr := fun p hp hp16 hs hd => payout_read hRW hT hPre hSp hSpHi p hp hp16 hs hd
    have eD := pr (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have eB := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (by omega) (by omega) (by omega) (by omega)
    have eC := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (by omega) (by omega)
    have eR := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega) (by omega) (by omega)
    refine ⟨by rw [eD, k1], by unfold fld; rw [eB, k2], by unfold fld; rw [eC, k3], by unfold fld; rw [eR, k4], ?_⟩
    unfold fld
    rw [eB, eC, eR, k2, k3, k4]
    exact borrow_assets_same _ _ _ _ (UInt64.le_iff_toNat_le.mp hle)
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 104 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) hC hB hR hD hle n1 n2
    obtain ⟨k1, k2, k3, k4⟩ := core
    have pr := fun p hp hp16 hs hd => payout_read hRW hT hPre hSp hSpHi p hp hp16 hs hd
    have eD := pr (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have eB := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (by omega) (by omega) (by omega) (by omega)
    have eC := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (by omega) (by omega)
    have eR := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega) (by omega) (by omega)
    refine ⟨by rw [eD, k1], by unfold fld; rw [eB, k2], by unfold fld; rw [eC, k3], by unfold fld; rw [eR, k4], ?_⟩
    unfold fld
    rw [eB, eC, eR, k2, k3, k4]
    exact borrow_assets_same _ _ _ _ (UInt64.le_iff_toNat_le.mp hle)

end Loanr.Proofs.BorrowFinal

#print axioms Loanr.Proofs.BorrowFinal.handleBorrow_final
#print axioms Loanr.Proofs.BorrowFinal.handleBorrow_final_fields
