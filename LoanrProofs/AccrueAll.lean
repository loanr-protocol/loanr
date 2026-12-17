/-
  loanr proofs, part 21: accrueAll (both reserves plus the market timestamp), source level.
-/
import LoanrProofs.Accrue
import LoanrProofs.WriteOffFrame

namespace Loanr.Proofs.AccrueAll
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Layout Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Accrue Loanr.Proofs.WriteOffFrame

/-- The accrual rule on one reserve's numbers (index I, borrows B, protocol reserve R, cash
    C, total shares S, before and after): either nothing changed, or the index rose from
    I > 0 to newIdx, borrows became floor(B x newIdx / I) >= B, the reserve grew by exactly
    floor(interest x 1000 / 10000), and cash and total shares are unchanged. -/
def AccrueSpec (I B R C S I' B' R' C' S' : Nat) : Prop :=
  (I' = I ∧ B' = B ∧ R' = R ∧ C' = C ∧ S' = S) ∨
  ∃ newIdx newBor toRes : Nat,
    0 < I ∧ I ≤ newIdx ∧ B ≤ newBor ∧ newBor = B * newIdx / I ∧ toRes = (newBor - B) * 1000 / 10000 ∧
    I' = newIdx ∧ B' = newBor ∧ R' = R + toRes ∧ C' = C ∧ S' = S

/-- Under the accrual rule, supplier assets (cash + borrows - reserve) never go down. -/
theorem AccrueSpec.assets_mono {I B R C S I' B' R' C' S' : Nat}
    (h : AccrueSpec I B R C S I' B' R' C' S') : assets C B R ≤ assets C' B' R' := by
  rcases h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨newIdx, newBor, toRes, -, -, hg, -, ht, -, rfl, rfl, rfl, -⟩
  · exact Nat.le_refl _
  · rw [ht]; exact accrue_assets_nondecreasing _ _ _ _ hg

abbrev F5 (t : SvmState) (market : AccountView) (a : UInt8) :=
  (fld t market a R_INDEX, fld t market a R_BORROWS, fld t market a R_RESERVES, fld t market a R_CASH,
    fld t market a R_SHARES)

/-- A1 restated as AccrueSpec on the five fields. -/
theorem accrueReserve_spec {market : AccountView} {a : UInt8} {lastTs now : UInt64} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64)
    (hsp32 : 32 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h : accrueReserve market a lastTs now s = .ok () s') :
    AccrueSpec (fld s market a R_INDEX) (fld s market a R_BORROWS) (fld s market a R_RESERVES)
      (fld s market a R_CASH) (fld s market a R_SHARES)
      (fld s' market a R_INDEX) (fld s' market a R_BORROWS) (fld s' market a R_RESERVES)
      (fld s' market a R_CASH) (fld s' market a R_SHARES) := by
  rcases accrueReserve_end_state ha hM hsp32 hspM h with rfl |
    ⟨newIdx, newBor, toRes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inr ⟨newIdx.toNat, newBor.toNat, toRes.toNat, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

set_option maxHeartbeats 4000000 in
/-- accrueReserve moves the stack pointer down by at most 32 and changes no 8-byte read at
    or above the entry stack pointer except its own reserve's index, borrows and protocol
    reserve. -/
theorem accrueReserve_frame {market : AccountView} {a : UInt8} {lastTs now : UInt64} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64)
    (hsp32 : 32 ≤ s.stackSp.toNat)
    (h : accrueReserve market a lastTs now s = .ok () s') :
    s.stackSp.toNat - 32 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff a + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff a + R_RESERVES))) q →
      s'.readU64 q = s.readU64 q := by
  unfold accrueReserve rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  split at h
  · replace h := SvmPeel.bind_rawLoadU64_ok h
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
    have F12 := F1.trans (mulDivDown_fr (by have := F1.1; omega) hd).1
    have F123 := F12.trans (mulDivDown_fr (by have := F12.1; omega) hb).1
    have F := F123.trans (mulDivDown_fr (by have := F123.1; omega) hr).1
    rcases ha with rfl | rfl
    · have aI := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
      have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
      exact ⟨(by have := F.1; omega : s.stackSp.toNat - 32 ≤ u4.stackSp.toNat), F.2.1, fun q hq hq16 hI hB hR => by
        rw [rd_wr_ne _ _ _ _ (by omega) (by omega) hR, rd_wr_ne _ _ _ _ (by omega) (by omega) hB,
          rd_wr_ne _ _ _ _ (by omega) (by omega) hI]
        exact F.2.2 q hq hq16⟩
    · have aI := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
      have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
      exact ⟨(by have := F.1; omega : s.stackSp.toNat - 32 ≤ u4.stackSp.toNat), F.2.1, fun q hq hq16 hI hB hR => by
        rw [rd_wr_ne _ _ _ _ (by omega) (by omega) hR, rd_wr_ne _ _ _ _ (by omega) (by omega) hB,
          rd_wr_ne _ _ _ _ (by omega) (by omega) hI]
        exact F.2.2 q hq hq16⟩

  · have hs := ((pure_ok_iff _ _ _ _).mp h).2
    subst hs
    exact ⟨by omega, Nat.le_refl _, fun _ _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 8000000 in
/-- AA1 (source level). End state of the program's accrueAll: with lastTs the market's
    stored timestamp, reserve 0 and reserve 1 each follow the accrual rule (AccrueSpec,
    hence supplier assets do not go down in either), and the stored timestamp becomes now
    if now > lastTs and is unchanged otherwise. Hypotheses: market below the top of memory
    with 500 bytes to spare, 64 bytes of stack room, stack pointer at or below the market. -/
theorem accrueAll_end_state {market : AccountView} {now : UInt64} {s s' : SvmState}
    (hM : market.toNat + 500 < 2 ^ 64)
    (hsp64 : 64 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h : accrueAll market now s = .ok () s') :
    AccrueSpec (fld s market 0 R_INDEX) (fld s market 0 R_BORROWS) (fld s market 0 R_RESERVES)
      (fld s market 0 R_CASH) (fld s market 0 R_SHARES)
      (fld s' market 0 R_INDEX) (fld s' market 0 R_BORROWS) (fld s' market 0 R_RESERVES)
      (fld s' market 0 R_CASH) (fld s' market 0 R_SHARES) ∧
    AccrueSpec (fld s market 1 R_INDEX) (fld s market 1 R_BORROWS) (fld s market 1 R_RESERVES)
      (fld s market 1 R_CASH) (fld s market 1 R_SHARES)
      (fld s' market 1 R_INDEX) (fld s' market 1 R_BORROWS) (fld s' market 1 R_RESERVES)
      (fld s' market 1 R_CASH) (fld s' market 1 R_SHARES) ∧
    s'.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) =
      (if now > s.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) then now
       else s.readU64 (market + (ABI.accDataOffset + M_LAST_TS))) := by
  unfold accrueAll rd at h
  unfold AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨⟨⟩, u, h0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨⟨⟩, u2, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have sp0 := accrueReserve_frame (Or.inl rfl) hM (by omega) h0
  have spec0 := accrueReserve_spec (Or.inl rfl) hM (by omega) hspM h0
  have spec1 := accrueReserve_spec (Or.inr rfl) hM (by omega) (by omega) h1
  have fr1 := (accrueReserve_frame (Or.inr rfl) hM (by omega) h1).2.2
  have fr0 := sp0.2.2
  have aL := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have a0I := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have a0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have a0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have a0C := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have a0S := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
  have a1I := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have a1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have a1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have a1C := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have a1S := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
  -- reserve 0 fields: u2 = u (accrual of reserve 1 does not touch them)
  have e0I : u2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) =
      u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e0B : u2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) =
      u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e0R : u2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) =
      u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e0C : u2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
      u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e0S : u2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) =
      u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  -- reserve 1 fields: u = s (accrual of reserve 0 does not touch them)
  have e1I : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e1B : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e1R : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e1C : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have e1S : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have eL0 : u.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) =
      s.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) :=
    fr0 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  have eL1 : u2.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) =
      u.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) :=
    fr1 _ (by omega) (by omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
  unfold fld at spec0 spec1 ⊢
  rw [← e0I, ← e0B, ← e0R, ← e0C, ← e0S] at spec0
  rw [e1I, e1B, e1R, e1C, e1S] at spec1
  -- the timestamp write (or nothing)
  have both : (∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 → Apart (market + (ABI.accDataOffset + M_LAST_TS)) q → s'.readU64 q = u2.readU64 q) ∧
      s'.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) = (if now > s.readU64 (market + (ABI.accDataOffset + M_LAST_TS)) then now else s.readU64 (market + (ABI.accDataOffset + M_LAST_TS))) := by
    unfold wr AccountView.writeDataU64 at h
    split at h
    · rename_i hc
      have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
      subst hs
      exact ⟨fun q hq hA => rd_wr_ne _ _ _ _ (by omega) hq hA, by rw [readU64_writeU64_same', if_pos hc]⟩
    · rename_i hc
      have hs := ((pure_ok_iff _ _ _ _).mp h).2
      subst hs
      exact ⟨fun _ _ _ => rfl, by rw [if_neg hc, eL1, eL0]⟩
  have L := both.1
  refine ⟨?_, ?_, both.2⟩
  · rw [L _ (by omega) (by unfold Apart; omega), L _ (by omega) (by unfold Apart; omega),
      L _ (by omega) (by unfold Apart; omega), L _ (by omega) (by unfold Apart; omega),
      L _ (by omega) (by unfold Apart; omega)]
    exact spec0
  · rw [L _ (by omega) (by unfold Apart; omega), L _ (by omega) (by unfold Apart; omega),
      L _ (by omega) (by unfold Apart; omega), L _ (by omega) (by unfold Apart; omega),
      L _ (by omega) (by unfold Apart; omega)]
    exact spec1

end Loanr.Proofs.AccrueAll

#print axioms Loanr.Proofs.AccrueAll.accrueAll_end_state
