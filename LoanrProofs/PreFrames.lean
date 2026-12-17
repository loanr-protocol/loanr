/-
  loanr proofs, part 33: frames for the steps every handler runs before its bookkeeping
  (account checks, clock, interest, position check, debt refresh, liquidation check).
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff
import LoanrProofs.AccrueAll
import LoanrProofs.GateFrame
import LoanrProofs.WriteOffFrame

namespace Loanr.Proofs.PreFrames
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Accrue Loanr.Proofs.AccrueAll
open Loanr.Proofs.GateFrame Loanr.Proofs.WriteOffFrame

instance keyIs_pure (p : Ptr) (w0 w1 w2 w3 : UInt64) : PureOp (keyIs p w0 w1 w2 w3) := by
  unfold keyIs; infer_instance

theorem pure_state {α : Type} {m : SolanaM α} [hm : PureOp m] {a : α} {s s' : SvmState}
    (h : m s = .ok a s') : s' = s := by
  have := hm.pureM s a s' h
  exact this

instance checkMarket_pure (market : AccountView) (progId : Ptr) : PureOp (checkMarket market progId) := by
  unfold checkMarket rd AccountView.readDataU64; infer_instance

instance checkTokenProg_pure (t : AccountView) : PureOp (checkTokenProg t) := by
  unfold checkTokenProg; infer_instance

instance checkMint_pure (m : AccountView) (a : UInt8) : PureOp (checkMint m a) := by
  unfold checkMint; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance checkTokenAccounts_pure (market mint vault other tokenProg : AccountView) (a : UInt8) :
    PureOp (checkTokenAccounts market mint vault other tokenProg a) := by
  unfold checkTokenAccounts; infer_instance

instance requireOwner_pure (pos owner : AccountView) : PureOp (requireOwner pos owner) := by
  unfold requireOwner; infer_instance

instance checkAuthority_pure (market auth : AccountView) : PureOp (checkAuthority market auth) := by
  unfold checkAuthority; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Checking an existing position (mayOpen = false) changes no state. -/
theorem openOrCheck_false_state {pos market owner : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : openOrCheckPosition pos market owner progId false s = .ok u s') : s' = s := by
  unfold openOrCheckPosition rd AccountView.readDataU64 at h
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  exact pure_state h

/-- The clock read only writes 40 bytes of stack below the entry stack pointer. -/
theorem unixNow_fr {t : UInt64} {s s' : SvmState} (hSp : 48 ≤ s.stackSp.toNat)
    (h : unixNow s = .ok t s') : Fr s s' 40 := by
  unfold unixNow at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, pure_ok_iff] at h
  obtain ⟨buf, s1, ⟨hbuf, hs1⟩, rc, s2, hclk, x2, s3, ⟨hrc, hs3⟩, v, s4, hld, x4, s5, ⟨hlt, hs5⟩, ht, hs'⟩ := h
  rw [hs3] at hld
  have e4 : s4 = s2 := pure_state hld
  rw [hs', hs5, e4]
  rw [hs1] at hclk
  clear hld hs' hs5 e4 hs3 hs1
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign] at hbuf
  subst hbuf
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  have hSpNe : s.stackSp - 40 ≠ 0 := fun hz => by
    have := congrArg UInt64.toNat hz; rw [hSubNat] at this; change s.stackSp.toNat - 40 = 0 at this; omega
  unfold getClock sysGetClock at hclk
  have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
  rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
  split at hclk
  · cases hclk
  · cases hclk
    have hb := s.stackSp.toNat_lt
    have hOff : ∀ c : UInt64, c.toNat ≤ 32 → (s.stackSp - 40 + c).toNat = s.stackSp.toNat - 40 + c.toNat :=
      fun c hc => by rw [u64_add_toNat_noWrap (by omega), hSubNat]
    have o8 := hOff 8 (by decide); have o16 := hOff 16 (by decide)
    have o24 := hOff 24 (by decide); have o32 := hOff 32 (by decide)
    have c8 : (8 : UInt64).toNat = 8 := rfl
    have c16 : (16 : UInt64).toNat = 16 := rfl
    have c24 : (24 : UInt64).toNat = 24 := rfl
    have c32 : (32 : UInt64).toNat = 32 := rfl
    refine ⟨?_, ?_, fun q hq hq16 => ?_⟩
    · show s.stackSp.toNat - 40 ≤ (s.stackSp - 40).toNat; omega
    · show (s.stackSp - 40).toNat ≤ s.stackSp.toNat; omega
    · rw [rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rfl

/-- Debt refresh writes only the position's debt and index snapshot in asset a, plus at most
    one 8-byte stack slot below its entry stack pointer. -/
theorem refreshDebt_fr {market pos : AccountView} {a : UInt8} {s s' : SvmState}
    (hsp8 : 8 ≤ s.stackSp.toNat)
    (hD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat + 8 ≤ 2 ^ 64)
    (hN : (pos + (ABI.accDataOffset + posSnapOff a)).toNat + 8 ≤ 2 ^ 64)
    (h : refreshDebt market pos a s = .ok () s') :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff a)) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff a)) q →
      s'.readU64 q = s.readU64 q := by
  unfold refreshDebt rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  split at h
  · have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨by show _ ≤ s.stackSp.toNat; omega, by show s.stackSp.toNat ≤ _; omega,
      fun q hq hq16 _ aN => rd_wr_ne _ _ _ _ hN (by omega) aN⟩
  · have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h
    obtain ⟨nd, u, hmd, h⟩ := hn
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    unfold mulDivUp at hmd
    obtain ⟨-, -, hsp, hmem⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hsp8 hmd
    have e8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      u64_sub_toNat_noWrap (by show (8:UInt64).toNat ≤ _; exact hsp8)
    have hspN : s.stackSp.toNat - 8 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ s.stackSp.toNat := by
      rcases hsp with e | e <;> rw [e] <;> omega
    refine ⟨by show _ ≤ u.stackSp.toNat; omega, by show u.stackSp.toNat ≤ _; omega, fun q hq hq16 aD aN => ?_⟩
    rw [rd_wr_ne _ _ _ _ hN (by omega) aN, rd_wr_ne _ _ _ _ hD (by omega) aD]
    apply readU64_eq_of_mem_agree (by omega)
    intro x hx
    apply hmem
    right
    unfold inSpanNat at hx
    exact UInt64.le_iff_toNat_le.mpr (by omega)

set_option maxHeartbeats 4000000 in
/-- The liquidation check only uses stack below its entry stack pointer. -/
theorem requireLiquidatable_fr {market pos pS pU : AccountView} {now : UInt64} {r : UInt64 × UInt64}
    {s s' : SvmState} (h96 : 96 ≤ s.stackSp.toNat)
    (h : requireLiquidatable market pos pS pU now s = .ok r s') : Fr s s' 96 := by
  unfold requireLiquidatable at h
  obtain ⟨⟨p0, k0⟩, u1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F1 := readPrice_fr (by omega) h1
  dsimp only at h
  obtain ⟨⟨p1, k1⟩, u2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F2 := F1.trans (readPrice_fr (by have := F1.1; omega) h2)
  dsimp only at h
  obtain ⟨⟨d, bl, ll⟩, u3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have F3 := F2.trans (positionValues_fr (by have := F2.1; omega) h3)
  dsimp only at h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  have hs := ((pure_ok_iff _ _ _ _).mp h).2
  subst hs
  exact Fr.mono F3 (by omega)

set_option maxHeartbeats 4000000 in
/-- Interest accrual writes only both reserves' index, borrows and protocol reserve and the
    market's timestamp, plus stack below its entry stack pointer. -/
theorem accrueAll_fr {market : AccountView} {now : UInt64} {s s' : SvmState}
    (hM : market.toNat + 500 < 2 ^ 64) (hsp64 : 64 ≤ s.stackSp.toNat)
    (h : accrueAll market now s = .ok () s') :
    s.stackSp.toNat - 64 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q → Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q → Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q → Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q → Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      s'.readU64 q = s.readU64 q := by
  unfold accrueAll rd at h
  unfold AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨⟨⟩, u, h0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨⟨⟩, u2, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have sp0 := accrueReserve_frame (Or.inl rfl) hM (by omega) h0
  have sp1 := accrueReserve_frame (Or.inr rfl) hM (by have := sp0.1; omega) h1
  have aL := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have core : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q → Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q → Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q → Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q → Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      u2.readU64 q = s.readU64 q := fun q hq hq16 a0 b0 r0 a1 b1 r1 => by
    rw [sp1.2.2 q (by have := sp0.2.1; omega) hq16 a1 b1 r1, sp0.2.2 q hq hq16 a0 b0 r0]
  split at h
  · unfold wr AccountView.writeDataU64 at h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    refine ⟨by show _ ≤ u2.stackSp.toNat; have := sp0.1; have := sp1.1; omega,
      by show u2.stackSp.toNat ≤ _; have := sp0.2.1; have := sp1.2.1; omega,
      fun q hq hq16 a0 b0 r0 a1 b1 r1 aT => ?_⟩
    rw [rd_wr_ne _ _ _ _ (by omega) (by omega) aT]
    exact core q hq hq16 a0 b0 r0 a1 b1 r1
  · have hs := ((pure_ok_iff _ _ _ _).mp h).2
    subst hs
    exact ⟨by have := sp0.1; have := sp1.1; omega, by have := sp0.2.1; have := sp1.2.1; omega,
      fun q hq hq16 a0 b0 r0 a1 b1 r1 _ => core q hq hq16 a0 b0 r0 a1 b1 r1⟩

end Loanr.Proofs.PreFrames
