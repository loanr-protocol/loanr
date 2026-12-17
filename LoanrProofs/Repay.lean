/-
  loanr proofs, part 8: the program's Repay handler end state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Repay
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

/-- Core: the three bookkeeping writes at the end of Repay, read back. -/
theorem repay_core (t : SvmState) (cA bA rA dA : UInt64) (M P c e : Nat) (v pay : UInt64)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hc : c + 24 ≤ 400) (he : e + 8 ≤ 400)
    (hdisj : P + 400 ≤ M ∨ M + 400 ≤ P)
    (hcA : cA.toNat = M + c) (hbA : bA.toNat = M + c + 8) (hrA : rA.toNat = M + c + 16)
    (hdA : dA.toNat = P + e)
    (hno : (((t.writeU64 dA v).writeU64 bA (satSub ((t.writeU64 dA v).readU64 bA) pay)).readU64 cA).toNat
        + pay.toNat < 2 ^ 64) :
    let t1 := t.writeU64 dA v
    let t2 := t1.writeU64 bA (satSub (t1.readU64 bA) pay)
    let s' := t2.writeU64 cA (t2.readU64 cA + pay)
    s'.readU64 dA = v ∧
    (s'.readU64 bA).toNat = (t.readU64 bA).toNat - pay.toNat ∧
    (s'.readU64 cA).toNat = (t.readU64 cA).toNat + pay.toNat ∧
    s'.readU64 rA = t.readU64 rA := by
  intro t1 t2 s'
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (u : SvmState) w, (u.writeU64 p w).readU64 q = u.readU64 q :=
    fun p q hp hq hd u w => rd_wr_ne u p q w hp hq hd
  have e1 : t1.readU64 bA = t.readU64 bA := nd dA bA (by omega) (by omega) (by omega) t v
  have e2 : t2.readU64 cA = t.readU64 cA := by
    show (t1.writeU64 bA _).readU64 cA = _
    rw [nd bA cA (by omega) (by omega) (by omega), nd dA cA (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (t2.writeU64 cA _).readU64 dA = _
    rw [nd cA dA (by omega) (by omega) (by omega)]
    show (t1.writeU64 bA _).readU64 dA = _
    rw [nd bA dA (by omega) (by omega) (by omega), readU64_writeU64_same']
  · show ((t2.writeU64 cA _).readU64 bA).toNat = _
    rw [nd cA bA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 bA _).readU64 bA).toNat = _
    rw [readU64_writeU64_same', e1, satSub_toNat]
  · show ((t2.writeU64 cA _).readU64 cA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap hno, e2]
  · show (t2.writeU64 cA _).readU64 rA = _
    rw [nd cA rA (by omega) (by omega) (by omega)]
    show (t1.writeU64 bA _).readU64 rA = _
    rw [nd bA rA (by omega) (by omega) (by omega), nd dA rA (by omega) (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
/-- P1 (source level, exact). Every successful Repay ends with exactly these writes,
    starting from the state t just after the token transfer into the vault: the
    position's debt in asset a becomes debt - pay, total borrows become
    satSub(borrows, pay), and cash becomes cash + pay with no u64 overflow, where
    pay = min(requested, refreshed debt). -/
theorem handleRepay_end_state {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos : AccountView) (a : UInt8) (req debt : UInt64) (t : SvmState),
      let pay := if req ≥ debt then debt else req
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (debt - pay)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) pay)
      (t2.readU64 C).toNat + pay.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 C (t2.readU64 C + pay) := by
  unfold handleRepay at h
  iterate 22 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h tokenTransferChecked
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, t, -, h⟩ := hn
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨v, t3, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hno, hv, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst hv ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  subst hs
  exact ⟨_, _, _, _, _, t, hno, rfl⟩

/-- Field of the position account as a number. -/
abbrev pfld (t : SvmState) (pos : AccountView) (off : UInt64) : Nat :=
  (t.readU64 (pos + (ABI.accDataOffset + off))).toNat

set_option maxHeartbeats 4000000 in
/-- P2 (source level). Every successful Repay, read field by field: with pay =
    min(requested, debt) and t the state right after the transfer in, the debt
    left is debt - pay, borrows drop by pay, cash grows by pay, the protocol
    reserve is unchanged, and so supplier assets (cash + borrows - reserve) do
    not go down. Layout hypotheses as in W1 (asset 0 or 1, accounts 500+ bytes apart). -/
theorem handleRepay_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos : AccountView) (a : UInt8) (req debt : UInt64) (t : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      let pay := if req ≥ debt then debt else req
      s'.readU64 (pos + (ABI.accDataOffset + posDebtOff a)) = debt - pay ∧
      fld s' market a R_BORROWS = fld t market a R_BORROWS - pay.toNat ∧
      fld s' market a R_CASH = fld t market a R_CASH + pay.toNat ∧
      fld s' market a R_RESERVES = fld t market a R_RESERVES ∧
      assets (fld t market a R_CASH) (fld t market a R_BORROWS) (fld t market a R_RESERVES) ≤
        assets (fld s' market a R_CASH) (fld s' market a R_BORROWS) (fld s' market a R_RESERVES) := by
  obtain ⟨market, pos, a, req, debt, t, hno, hs⟩ := handleRepay_end_state h
  refine ⟨market, pos, a, req, debt, t, ?_⟩
  intro ha hM hP hdisj pay
  subst hs
  rcases ha with rfl | rfl
  · have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 88 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 208 (by decide) (by omega)])
        (by rw [addr_eq _ _ 216 (by decide) (by omega)])
        (by rw [addr_eq _ _ 224 (by decide) (by omega)])
        (by rw [addr_eq _ _ 176 (by decide) (by omega)]) hno
    obtain ⟨k1, k2, k3, k4⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], by unfold fld; rw [k4], ?_⟩
    unfold fld
    rw [k2, k3, k4]
    exact repay_assets_nondecreasing _ _ _ _
  · have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 104 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 256 (by decide) (by omega)])
        (by rw [addr_eq _ _ 264 (by decide) (by omega)])
        (by rw [addr_eq _ _ 272 (by decide) (by omega)])
        (by rw [addr_eq _ _ 192 (by decide) (by omega)]) hno
    obtain ⟨k1, k2, k3, k4⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], by unfold fld; rw [k4], ?_⟩
    unfold fld
    rw [k2, k3, k4]
    exact repay_assets_nondecreasing _ _ _ _

end Loanr.Proofs.Repay

#print axioms Loanr.Proofs.Repay.handleRepay_end_state
#print axioms Loanr.Proofs.Repay.handleRepay_fields
