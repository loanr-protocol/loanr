/-
  loanr proofs, part 9: the program's Deposit handler end state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Deposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

set_option maxHeartbeats 4000000 in
/-- D1 (source level, exact). Every successful Deposit ends with exactly these writes,
    starting from the state t just after the token transfer into the vault: cash
    becomes cash + amount, the reserve's total shares become total + shares (total is
    the share count the handler read before the transfer), and the position's
    shares become posShares + shares, with no u64 overflow in any of the three. -/
theorem handleDeposit_end_state {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos : AccountView) (a : UInt8) (amount total shares : UInt64) (t : SvmState),
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let S := market + (ABI.accDataOffset + (reserveOff a + R_SHARES))
      let Q := pos + (ABI.accDataOffset + posSharesOff a)
      let t1 := t.writeU64 C (t.readU64 C + amount)
      let t2 := t1.writeU64 S (total + shares)
      (t.readU64 C).toNat + amount.toNat < 2 ^ 64 ∧
      total.toNat + shares.toNat < 2 ^ 64 ∧
      (t2.readU64 Q).toNat + shares.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 Q (t2.readU64 Q + shares) := by
  unfold handleDeposit at h
  iterate 27 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  split at h
  · iterate 2 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
    bind_head_is h tokenTransferChecked
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, t, -, h⟩ := hn
    try dsimp only at h
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v1, u1, hc1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    obtain ⟨v2, u2, hc2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v3, u3, hc3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, n1, n2, n3, rfl⟩
  · iterate 3 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
    bind_head_is h tokenTransferChecked
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, t, -, h⟩ := hn
    try dsimp only at h
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v1, u1, hc1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    obtain ⟨v2, u2, hc2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v3, u3, hc3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, n1, n2, n3, rfl⟩

/-- Core: the three bookkeeping writes at the end of Deposit, read back. -/
theorem deposit_core (t : SvmState) (cA sA qA : UInt64) (M P c e : Nat) (amount total shares : UInt64)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hc : c + 32 ≤ 400) (he : e + 8 ≤ 400)
    (hdisj : P + 400 ≤ M ∨ M + 400 ≤ P)
    (hcA : cA.toNat = M + c) (hsA : sA.toNat = M + c + 24) (hqA : qA.toNat = P + e)
    (n1 : (t.readU64 cA).toNat + amount.toNat < 2 ^ 64)
    (n2 : total.toNat + shares.toNat < 2 ^ 64)
    (n3 : (((t.writeU64 cA (t.readU64 cA + amount)).writeU64 sA (total + shares)).readU64 qA).toNat
        + shares.toNat < 2 ^ 64) :
    let t1 := t.writeU64 cA (t.readU64 cA + amount)
    let t2 := t1.writeU64 sA (total + shares)
    let s' := t2.writeU64 qA (t2.readU64 qA + shares)
    (s'.readU64 cA).toNat = (t.readU64 cA).toNat + amount.toNat ∧
    (s'.readU64 sA).toNat = total.toNat + shares.toNat ∧
    (s'.readU64 qA).toNat = (t.readU64 qA).toNat + shares.toNat := by
  intro t1 t2 s'
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (u : SvmState) w, (u.writeU64 p w).readU64 q = u.readU64 q :=
    fun p q hp hq hd u w => rd_wr_ne u p q w hp hq hd
  have e2 : t2.readU64 qA = t.readU64 qA := by
    show (t1.writeU64 sA _).readU64 qA = _
    rw [nd sA qA (by omega) (by omega) (by omega), nd cA qA (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · show ((t2.writeU64 qA _).readU64 cA).toNat = _
    rw [nd qA cA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 sA _).readU64 cA).toNat = _
    rw [nd sA cA (by omega) (by omega) (by omega), readU64_writeU64_same', u64_add_toNat_noWrap n1]
  · show ((t2.writeU64 qA _).readU64 sA).toNat = _
    rw [nd qA sA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 sA _).readU64 sA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap n2]
  · show ((t2.writeU64 qA _).readU64 qA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap n3, e2]

set_option maxHeartbeats 4000000 in
/-- D2 (source level). Every successful Deposit, read field by field from the state t
    right after the transfer in: cash grows by exactly amount, the reserve's total
    shares become total + shares, and the position's shares grow by exactly the same
    shares (so a deposit moves total shares and the sum of position shares by the same
    amount, given total was the market's share count). Layout hypotheses as in W1. -/
theorem handleDeposit_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos : AccountView) (a : UInt8) (amount total shares : UInt64) (t : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      fld s' market a R_CASH = fld t market a R_CASH + amount.toNat ∧
      fld s' market a R_SHARES = total.toNat + shares.toNat ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
        (t.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat + shares.toNat := by
  obtain ⟨market, pos, a, amount, total, shares, t, n1, n2, n3, hs⟩ := handleDeposit_end_state h
  refine ⟨market, pos, a, amount, total, shares, t, ?_⟩
  intro ha hM hP hdisj
  subst hs
  rcases ha with rfl | rfl
  · have core := deposit_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 208 (by decide) (by omega)])
        (by rw [addr_eq _ _ 232 (by decide) (by omega)])
        (by rw [addr_eq _ _ 160 (by decide) (by omega)]) n1 n2 n3
    exact core
  · have core := deposit_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 256 (by decide) (by omega)])
        (by rw [addr_eq _ _ 280 (by decide) (by omega)])
        (by rw [addr_eq _ _ 168 (by decide) (by omega)]) n1 n2 n3
    exact core

end Loanr.Proofs.Deposit

#print axioms Loanr.Proofs.Deposit.handleDeposit_end_state
#print axioms Loanr.Proofs.Deposit.handleDeposit_fields
