/-
  loanr proofs, part 13: the program's interest accrual (accrueReserve) end state,
  source level, matched to the accrual model (S5).
-/
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Accrue
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Layout Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

/-- A step that moves the stack pointer down by at most k and leaves every 8-byte read
    at or above the old stack pointer unchanged. -/
def Fr (s s1 : SvmState) (k : Nat) : Prop :=
  s.stackSp.toNat - k ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 → s1.readU64 p = s.readU64 p

theorem Fr.refl (s : SvmState) : Fr s s 0 := ⟨by omega, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Fr.trans {s s1 s2 : SvmState} {k1 k2 : Nat} (h1 : Fr s s1 k1) (h2 : Fr s1 s2 k2) :
    Fr s s2 (k1 + k2) := by
  refine ⟨by have := h1.1; have := h2.1; omega, Nat.le_trans h2.2.1 h1.2.1, fun p hp hp16 => ?_⟩
  rw [h2.2.2 p (Nat.le_trans h1.2.1 hp) hp16, h1.2.2 p hp hp16]

theorem Fr.of_eq {s s1 : SvmState} {v : UInt64} (hsp8 : 8 ≤ s.stackSp.toNat)
    (hfr : s1 = s ∨ s1 = { s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) v) : Fr s s1 8 := by
  have e8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    u64_sub_toNat_noWrap (by show (8:UInt64).toNat ≤ _; exact hsp8)
  rcases hfr with rfl | rfl
  · exact ⟨by omega, Nat.le_refl _, fun _ _ _ => rfl⟩
  · refine ⟨?_, ?_, fun p hp hp16 => ?_⟩
    · show s.stackSp.toNat - 8 ≤ (s.stackSp - 8).toNat; omega
    · show (s.stackSp - 8).toNat ≤ s.stackSp.toNat; omega
    · have hlt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
      rw [rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rfl

theorem mulDivDown_fr {a b d q : UInt64} {s s1 : SvmState} (hsp8 : 8 ≤ s.stackSp.toNat)
    (h : mulDivDown a b d s = .ok q s1) :
    Fr s s1 8 ∧ 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  unfold mulDivDown at h
  have ⟨hd, hq, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64_lift hsp8 h
  exact ⟨Fr.of_eq hsp8 (LeanSVM.Verify.MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h), hd, hq⟩

theorem utilizationBps_fr {b A q : UInt64} {s s1 : SvmState} (hsp8 : 8 ≤ s.stackSp.toNat)
    (h : utilizationBps b A s = .ok q s1) : Fr s s1 8 := by
  unfold utilizationBps at h
  split at h
  · rw [((pure_ok_iff _ _ _ _).mp h).2]; exact ⟨by omega, Nat.le_refl _, fun _ _ _ => rfl⟩
  · split at h
    · rw [((pure_ok_iff _ _ _ _).mp h).2]; exact ⟨by omega, Nat.le_refl _, fun _ _ _ => rfl⟩
    · exact (mulDivDown_fr hsp8 h).1

/-- Core: the three writes at the end of accrueReserve, read back. -/
theorem accrue_core (u : SvmState) (iA bA rA cA sA : UInt64) (M c : Nat) (x y z : UInt64)
    (hM : M + 400 < 2 ^ 64) (hc : c + 40 ≤ 400)
    (hiA : iA.toNat = M + c + 32) (hbA : bA.toNat = M + c + 8) (hrA : rA.toNat = M + c + 16)
    (hcA : cA.toNat = M + c) (hsA : sA.toNat = M + c + 24) :
    let s' := ((u.writeU64 iA x).writeU64 bA y).writeU64 rA z
    s'.readU64 iA = x ∧ s'.readU64 bA = y ∧ s'.readU64 rA = z ∧
    s'.readU64 cA = u.readU64 cA ∧ s'.readU64 sA = u.readU64 sA := by
  intro s'
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (w : SvmState) v, (w.writeU64 p v).readU64 q = w.readU64 q :=
    fun p q hp hq hd w v => rd_wr_ne w p q v hp hq hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (((u.writeU64 iA x).writeU64 bA y).writeU64 rA z).readU64 iA = x
    rw [nd rA iA (by omega) (by omega) (by omega), nd bA iA (by omega) (by omega) (by omega),
      readU64_writeU64_same']
  · show (((u.writeU64 iA x).writeU64 bA y).writeU64 rA z).readU64 bA = y
    rw [nd rA bA (by omega) (by omega) (by omega), readU64_writeU64_same']
  · show (((u.writeU64 iA x).writeU64 bA y).writeU64 rA z).readU64 rA = z
    rw [readU64_writeU64_same']
  · show (((u.writeU64 iA x).writeU64 bA y).writeU64 rA z).readU64 cA = _
    rw [nd rA cA (by omega) (by omega) (by omega), nd bA cA (by omega) (by omega) (by omega),
      nd iA cA (by omega) (by omega) (by omega)]
  · show (((u.writeU64 iA x).writeU64 bA y).writeU64 rA z).readU64 sA = _
    rw [nd rA sA (by omega) (by omega) (by omega), nd bA sA (by omega) (by omega) (by omega),
      nd iA sA (by omega) (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
/-- A1 (source level). End state of the program's accrueReserve for asset a. If no time
    passed or there are no borrows, nothing changes. Otherwise, with idx the old borrow
    index and bor the old borrows: idx > 0, the new index newIdx >= idx, the new borrows
    are exactly floor(bor x newIdx / idx) (so >= bor), the protocol reserve grows by
    exactly floor((newBor - bor) x 1000 / 10000) (10% of the interest), cash and total
    shares are unchanged, and supplier assets (cash + borrows - reserve) do not go down.
    This is the accrual model (S5: accrue_borrows_grow, accrue_assets_nondecreasing)
    holding on the program's real end state. Hypotheses: a is 0 or 1, the market
    account sits below the top of memory with 500 bytes to spare, and the stack pointer
    has 32 bytes of room and is at or below the market address. -/
theorem accrueReserve_end_state {market : AccountView} {a : UInt8} {lastTs now : UInt64} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64)
    (hsp32 : 32 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h : accrueReserve market a lastTs now s = .ok () s') :
    (s' = s) ∨
    ∃ newIdx newBor toRes : UInt64,
      0 < fld s market a R_INDEX ∧
      fld s market a R_INDEX ≤ newIdx.toNat ∧
      fld s market a R_BORROWS ≤ newBor.toNat ∧
      newBor.toNat = fld s market a R_BORROWS * newIdx.toNat / fld s market a R_INDEX ∧
      toRes.toNat = (newBor.toNat - fld s market a R_BORROWS) * 1000 / 10000 ∧
      fld s' market a R_INDEX = newIdx.toNat ∧
      fld s' market a R_BORROWS = newBor.toNat ∧
      fld s' market a R_RESERVES = fld s market a R_RESERVES + toRes.toNat ∧
      fld s' market a R_CASH = fld s market a R_CASH ∧
      fld s' market a R_SHARES = fld s market a R_SHARES ∧
      assets (fld s market a R_CASH) (fld s market a R_BORROWS) (fld s market a R_RESERVES) ≤
        assets (fld s' market a R_CASH) (fld s' market a R_BORROWS) (fld s' market a R_RESERVES) := by
  unfold accrueReserve rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  split at h
  · right
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨A, hA, h⟩ := bind_pureM_ok h
    obtain ⟨util, u1, hu, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    try dsimp only at h
    obtain ⟨dIdx, u2, hd, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    obtain ⟨newBor, u3, hb, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    try dsimp only at h
    obtain ⟨toRes, u4, hr, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    have F1 := utilizationBps_fr (by omega) hu
    obtain ⟨F2, _, _⟩ := mulDivDown_fr (by have := F1.1; omega) hd
    have F12 := F1.trans F2
    obtain ⟨F3, hidx0, hNB0⟩ := mulDivDown_fr (by have := F12.1; omega) hb
    have F123 := F12.trans F3
    obtain ⟨F4, _, hTR0⟩ := mulDivDown_fr (by have := F123.1; omega) hr
    have F := F123.trans F4
    have hNI : (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_INDEX))) + dIdx).toNat =
        (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_INDEX)))).toNat + dIdx.toNat :=
      u64_add_toNat_noWrap n1
    generalize s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_INDEX))) + dIdx = newIdx at hNI hNB0 hb ⊢
    have hidx : 0 < fld s market a R_INDEX := hidx0
    have hNB : newBor.toNat = fld s market a R_BORROWS * newIdx.toNat / fld s market a R_INDEX := hNB0
    have hgrow : fld s market a R_BORROWS ≤ newBor.toNat := by
      rw [hNB]; exact accrue_borrows_grow _ _ _ hidx (by unfold fld; omega)
    have hTR : toRes.toNat = (newBor.toNat - fld s market a R_BORROWS) * 1000 / 10000 := by
      rw [hTR0, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hgrow)]; rfl
    clear hTR0 hNB0 hidx0
    rcases ha with rfl | rfl
    · have hI := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
      have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
      have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
      have core := accrue_core u4 _ _ _ _ _ (market.toNat + 88) 120 newIdx newBor
        (u4.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) + toRes)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k1, k2, k3, k4, k5⟩ := core
      have fR := F.2.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega)
      have fC := F.2.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      have fS := F.2.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega)
      refine ⟨newIdx, newBor, toRes, hidx, ?_, ?_, hNB, hTR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold fld; omega
      · exact hgrow
      · unfold fld; rw [k1]
      · unfold fld; rw [k2]
      · unfold fld; rw [k3, u64_add_toNat_noWrap n2, fR]
      · unfold fld; rw [k4, fC]
      · unfold fld; rw [k5, fS]
      · unfold fld; rw [k2, k3, k4, fC, u64_add_toNat_noWrap n2, fR, hTR]
        exact accrue_assets_nondecreasing _ _ _ _ hgrow
    · have hI := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
      have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
      have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
      have core := accrue_core u4 _ _ _ _ _ (market.toNat + 88) 168 newIdx newBor
        (u4.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) + toRes)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k1, k2, k3, k4, k5⟩ := core
      have fR := F.2.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega)
      have fC := F.2.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      have fS := F.2.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega)
      refine ⟨newIdx, newBor, toRes, hidx, ?_, ?_, hNB, hTR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold fld; omega
      · exact hgrow
      · unfold fld; rw [k1]
      · unfold fld; rw [k2]
      · unfold fld; rw [k3, u64_add_toNat_noWrap n2, fR]
      · unfold fld; rw [k4, fC]
      · unfold fld; rw [k5, fS]
      · unfold fld; rw [k2, k3, k4, fC, u64_add_toNat_noWrap n2, fR, hTR]
        exact accrue_assets_nondecreasing _ _ _ _ hgrow

  · left
    exact ((pure_ok_iff _ _ _ _).mp h).2

end Loanr.Proofs.Accrue

#print axioms Loanr.Proofs.Accrue.accrueReserve_end_state
