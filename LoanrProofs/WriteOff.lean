/-
  loanr proofs, part 7: memory helpers and the program's bad-debt write-off
  (writeOffDebt) end state, source level.
-/
import LoanrProofs.SolvencySource

namespace Loanr.Proofs.WriteOff
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Layout Loanr.Program Loanr.MathOps Loanr.Proofs.Solvency

/-- Reading 8 bytes at q after writing 8 bytes at a non-overlapping p. -/
theorem rd_wr_ne (s : SvmState) (p q v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_writeU64_disjoint_span s p q v hp hq hd

theorem satSub_toNat (x y : UInt64) : (satSub x y).toNat = x.toNat - y.toNat := by
  unfold satSub
  split
  · rename_i h; rw [UInt64.toNat_sub_of_le _ _ h]
  · rename_i h
    have : x.toNat < y.toNat := by have := mt UInt64.le_iff_toNat_le.mpr h; omega
    simp; omega

theorem absorbed_sub_toNat (r d : UInt64) :
    (r - (if r ≥ d then d else r)).toNat = r.toNat - min r.toNat d.toNat := by
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_sub_of_le _ _ h]; omega
  · rename_i h
    have : r.toNat < d.toNat := by have := mt UInt64.le_iff_toNat_le.mpr h; omega
    simp; omega

theorem addr_eq (m k : UInt64) (n : Nat) (hk : k.toNat = n) (hm : m.toNat + n < 2 ^ 64) :
    (m + k).toNat = m.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hk]

/-- Core: the end state writeOffDebt produces, read back field by field. -/
theorem writeOff_core (s : SvmState) (cA bA rA dA : UInt64) (M P c e : Nat)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hc : c + 24 ≤ 400) (he : e + 8 ≤ 400)
    (hdisj : P + 400 ≤ M ∨ M + 400 ≤ P)
    (hcA : cA.toNat = M + c) (hbA : bA.toNat = M + c + 8) (hrA : rA.toNat = M + c + 16)
    (hdA : dA.toNat = P + e) :
    let r := s.readU64 rA
    let d := s.readU64 dA
    let X := r - (if r ≥ d then d else r)
    let s1 := s.writeU64 rA X
    let s' := (s1.writeU64 bA (satSub (s1.readU64 bA) d)).writeU64 dA 0
    (s'.readU64 rA).toNat = r.toNat - min r.toNat d.toNat ∧
    (s'.readU64 bA).toNat = (s.readU64 bA).toNat - d.toNat ∧
    s'.readU64 cA = s.readU64 cA ∧
    s'.readU64 dA = 0 := by
  intro r d X s1 s'
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (t : SvmState) v, (t.writeU64 p v).readU64 q = t.readU64 q :=
    fun p q hp hq hd t v => rd_wr_ne t p q v hp hq hd
  have e1 : s1.readU64 bA = s.readU64 bA := nd rA bA (by omega) (by omega) (by omega) s X
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (((s1.writeU64 bA _).writeU64 dA 0).readU64 rA).toNat = _
    rw [nd dA rA (by omega) (by omega) (by omega), nd bA rA (by omega) (by omega) (by omega),
      readU64_writeU64_same']
    exact absorbed_sub_toNat r d
  · show (((s1.writeU64 bA _).writeU64 dA 0).readU64 bA).toNat = _
    rw [nd dA bA (by omega) (by omega) (by omega), readU64_writeU64_same', e1, satSub_toNat]
  · show ((s1.writeU64 bA _).writeU64 dA 0).readU64 cA = _
    rw [nd dA cA (by omega) (by omega) (by omega), nd bA cA (by omega) (by omega) (by omega),
      nd rA cA (by omega) (by omega) (by omega)]
  · show ((s1.writeU64 bA _).writeU64 dA 0).readU64 dA = _
    rw [readU64_writeU64_same']

/-- Field of reserve a in the market account, as a number. -/
abbrev fld (t : SvmState) (market : AccountView) (a : UInt8) (off : UInt64) : Nat :=
  (t.readU64 (market + (ABI.accDataOffset + (reserveOff a + off)))).toNat

/-- W1 (source level). End state of the program's writeOffDebt for asset a: the
    position's debt in a goes to 0, the protocol reserve absorbs min(reserve, debt),
    total borrows drop by the debt (saturating), cash is untouched, and supplier
    assets drop by at most the part of the debt the reserve could not absorb.
    Hypotheses: a is 0 or 1 (the handlers check this), and the market and position
    accounts sit at least 500 bytes apart below the top of memory (true for distinct
    accounts in the Solana input buffer). -/
theorem writeOffDebt_end_state {market pos : AccountView} {a : UInt8} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hdisj : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (h : writeOffDebt market pos a s = .ok () s') :
    fld s' market a R_RESERVES = fld s market a R_RESERVES -
        min (fld s market a R_RESERVES) (s.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat ∧
    fld s' market a R_BORROWS = fld s market a R_BORROWS - (s.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat ∧
    fld s' market a R_CASH = fld s market a R_CASH ∧
    s'.readU64 (pos + (ABI.accDataOffset + posDebtOff a)) = 0 ∧
    assets (fld s market a R_CASH) (fld s market a R_BORROWS) (fld s market a R_RESERVES) ≤
      assets (fld s' market a R_CASH) (fld s' market a R_BORROWS) (fld s' market a R_RESERVES) +
        ((s.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat -
          min (fld s market a R_RESERVES) (s.readU64 (pos + (ABI.accDataOffset + posDebtOff a))).toNat) := by
  unfold writeOffDebt rd wr at h
  svm_peel_all h
  split at h
  · rename_i hz
    have hs := ((pure_ok_iff _ _ _ _).mp h).2
    rw [hs]
    have hz' : s.readU64 (pos + (ABI.accDataOffset + posDebtOff a)) = 0 := by simpa using hz
    rw [hz']
    simp
  · dsimp only at h
    unfold AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    rcases ha with rfl | rfl
    · have core := writeOff_core s
          (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
          (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
          (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
          (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
          (market.toNat + 88) (pos.toNat + 88) 120 88 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [addr_eq _ _ 208 (by decide) (by omega)])
          (by rw [addr_eq _ _ 216 (by decide) (by omega)])
          (by rw [addr_eq _ _ 224 (by decide) (by omega)])
          (by rw [addr_eq _ _ 176 (by decide) (by omega)])
      obtain ⟨k1, k2, k3, k4⟩ := core
      refine ⟨k1, k2, by unfold fld; rw [k3], k4, ?_⟩
      unfold fld
      rw [k1, k2, k3]
      exact writeoff_loss_bounded _ _ _ _
    · have core := writeOff_core s
          (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
          (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
          (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
          (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
          (market.toNat + 88) (pos.toNat + 88) 168 104 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [addr_eq _ _ 256 (by decide) (by omega)])
          (by rw [addr_eq _ _ 264 (by decide) (by omega)])
          (by rw [addr_eq _ _ 272 (by decide) (by omega)])
          (by rw [addr_eq _ _ 192 (by decide) (by omega)])
      obtain ⟨k1, k2, k3, k4⟩ := core
      refine ⟨k1, k2, by unfold fld; rw [k3], k4, ?_⟩
      unfold fld
      rw [k1, k2, k3]
      exact writeoff_loss_bounded _ _ _ _

end Loanr.Proofs.WriteOff
