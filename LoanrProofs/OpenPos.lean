/-
  loanr proofs, part 36: opening a position. openOrCheckPosition with mayOpen = true either
  changes nothing, or zeroes the 128-byte position data and writes its header: then both
  share fields read 0, the stack pointer is unchanged, and every read outside the position
  data is unchanged.
-/
import LoanrProofs.PreFrames
import LoanrProofs.Pin

namespace Loanr.Proofs.OpenPos
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.WriteOff Loanr.Proofs.PreFrames Loanr.Proofs.WriteOffFrame Loanr.Proofs.Pin

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- OP1. A position check that may open: either nothing changes, or the new position's
    shares in both reserves are 0, the stack pointer is unchanged, and every 8-byte read
    outside the position's 128 data bytes is unchanged. -/
theorem openOrCheck_true_cases {pos market owner : AccountView} {progId : Ptr} {s s' : SvmState}
    (hP : pos.toNat + 500 < 2 ^ 64)
    (h : openOrCheckPosition pos market owner progId true s = .ok () s') :
    s' = s ∨
      (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧ s'.stackSp = s.stackSp ∧
       s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = 0 ∧
       s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = 0 ∧
       ∀ q : UInt64, (q.toNat + 8 ≤ pos.toNat + 88 ∨ pos.toNat + 216 ≤ q.toNat) →
         q.toNat + 8 ≤ 2 ^ 64 → s'.readU64 q = s.readU64 q) := by
  unfold openOrCheckPosition rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  split at h
  · rename_i hc
    right
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, z, hZ, h⟩ := hn
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k1, hK1, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k2, hK2, h⟩ := hn
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    clear h
    have hDP : (AccountView.dataPtr pos).toNat = pos.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hN16 : (POS_SIZE >>> 3).toNat = 16 := by decide
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    have ZW := zeroWords_exact _ _ _ _ _ (by rw [hDP, hN16, hZ0]; omega) hZ
    rw [hDP, hN16, hZ0] at ZW
    have eO : (AccountView.dataPtr pos + P_OWNER).toNat = pos.toNat + 96 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have : P_OWNER.toNat = 8 := rfl; omega), hDP]; rfl
    have eK : (AccountView.dataPtr pos + P_MARKET).toNat = pos.toNat + 128 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have : P_MARKET.toNat = 40 := rfl; omega), hDP]; rfl
    have K1 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [eO]; omega) hK1
    have K2 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [eK]; omega) hK2
    rw [eO] at K1
    rw [eK] at K2
    have eM := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have eS0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eS1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have eQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    -- a read clear of the two pubkey slots, magic and snapshots passes from s' back to z
    have back : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
        (q.toNat + 8 ≤ pos.toNat + 88 ∨ pos.toNat + 160 ≤ q.toNat) →
        (q.toNat + 8 ≤ pos.toNat + 184 ∨ pos.toNat + 192 ≤ q.toNat) →
        (q.toNat + 8 ≤ pos.toNat + 200 ∨ pos.toNat + 208 ≤ q.toNat) →
        s'.readU64 q = z.readU64 q := by
      intro q hq8 hA hB hC
      rw [hs, rd_wr_ne _ _ _ _ (by omega) hq8 (by omega), rd_wr_ne _ _ _ _ (by omega) hq8 (by omega)]
      have r2 : k2.readU64 q = k1.readU64 q :=
        readU64_eq_of_mem_agree hq8 (fun x hx => K2.2 x (by unfold inSpanNat at hx; omega))
      have r1 : k1.readU64 q = (z.writeU64 (pos + (ABI.accDataOffset + P_MAGIC)) POS_MAGIC).readU64 q :=
        readU64_eq_of_mem_agree hq8 (fun x hx => K1.2 x (by unfold inSpanNat at hx; omega))
      rw [r2, r1, rd_wr_ne _ _ _ _ (by omega) hq8 (by omega)]
    have zero : ∀ q : UInt64, pos.toNat + 88 ≤ q.toNat → q.toNat + 8 ≤ pos.toNat + 216 →
        z.readU64 q = 0 := fun q h1 h2 =>
      readU64_of_mem_zero z q (by omega) (fun x hx1 hx2 => ZW.2.1 x (by omega) (by omega))
    refine ⟨by simpa using hc, ?_, ?_, ?_, ?_⟩
    · rw [hs]
      simp only [writeU64_stackSp]
      rw [K2.1, K1.1]
      simp only [writeU64_stackSp]
      exact ZW.1
    · rw [back _ (by omega) (by omega) (by omega) (by omega)]
      exact zero _ (by omega) (by omega)
    · rw [back _ (by omega) (by omega) (by omega) (by omega)]
      exact zero _ (by omega) (by omega)
    · intro q hq hq8
      rw [back q hq8 (by omega) (by omega) (by omega)]
      exact readU64_eq_of_mem_agree hq8 (fun x hx => ZW.2.2 x (by unfold inSpanNat at hx; omega))
  · left
    exact pure_state h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- OP2. Every successful position check (opening or not) leaves the position's magic set. -/
theorem openOrCheck_magic {pos market owner : AccountView} {progId : Ptr} {may : Bool} {s s' : SvmState}
    (hP : pos.toNat + 500 < 2 ^ 64)
    (h : openOrCheckPosition pos market owner progId may s = .ok () s') :
    s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  unfold openOrCheckPosition rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  split at h
  · have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, z, hZ, h⟩ := hn
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k1, hK1, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k2, hK2, h⟩ := hn
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    clear h
    have hDP : (AccountView.dataPtr pos).toNat = pos.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have eO : (AccountView.dataPtr pos + P_OWNER).toNat = pos.toNat + 96 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have : P_OWNER.toNat = 8 := rfl; omega), hDP]; rfl
    have eK : (AccountView.dataPtr pos + P_MARKET).toNat = pos.toNat + 128 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have : P_MARKET.toNat = 40 := rfl; omega), hDP]; rfl
    have K1 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [eO]; omega) hK1
    have K2 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [eK]; omega) hK2
    rw [eO] at K1
    rw [eK] at K2
    have eM := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have eS0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eS1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have hq8 : (pos + (ABI.accDataOffset + P_MAGIC)).toNat + 8 ≤ 2 ^ 64 := by rw [eM]; omega
    rw [hs, rd_wr_ne _ _ _ _ (by rw [eS1]; omega) hq8 (by rw [eS1, eM]; omega),
      rd_wr_ne _ _ _ _ (by rw [eS0]; omega) hq8 (by rw [eS0, eM]; omega)]
    have r2 : k2.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = k1.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) :=
      readU64_eq_of_mem_agree hq8 (fun x hx => K2.2 x (by unfold inSpanNat at hx; rw [eM] at hx; omega))
    have r1 : k1.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) =
        (z.writeU64 (pos + (ABI.accDataOffset + P_MAGIC)) POS_MAGIC).readU64 (pos + (ABI.accDataOffset + P_MAGIC)) :=
      readU64_eq_of_mem_agree hq8 (fun x hx => K1.2 x (by unfold inSpanNat at hx; rw [eM] at hx; omega))
    rw [r2, r1]
    exact SvmState.readU64_writeU64_same _ _ _
  · obtain ⟨hm, h⟩ := SvmPeel.bind_require_ok h
    have e := pure_state h
    subst e
    simpa using hm


set_option maxHeartbeats 4000000 in
/-- OP3. A position check that may not open passes only on a position whose magic is set at
    entry (through the clock read and the interest update, which do not touch the position). -/
theorem front_magic_false {market pos owner : AccountView} {progId : Ptr} {now : UInt64}
    {s u1 u2 u3 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 128 ≤ s.stackSp.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have mg := openOrCheck_magic hP hO
  have e := openOrCheck_false_state hO
  subst e
  have eMg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
  have y1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have y2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have y3 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have y4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have y5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have y6 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have y7 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  rw [← FN.2.2 _ (by rw [eMg]; omega) (by rw [eMg]; omega),
    ← FA.2.2 _ (by have := FN.2.1; rw [eMg]; omega) (by rw [eMg]; omega)
      (by unfold Apart; rw [y1, eMg]; omega) (by unfold Apart; rw [y2, eMg]; omega) (by unfold Apart; rw [y3, eMg]; omega)
      (by unfold Apart; rw [y4, eMg]; omega) (by unfold Apart; rw [y5, eMg]; omega) (by unfold Apart; rw [y6, eMg]; omega)
      (by unfold Apart; rw [y7, eMg]; omega)]
  exact mg

set_option maxHeartbeats 4000000 in
/-- After openOrCheckPosition (either branch), the position's stored market key equals the
    market account's key. Open branch: the key is copied in. Check branch: the program requires
    the two keys to be equal. -/
theorem openOrCheck_link {pos market owner : AccountView} {progId : Ptr} {may : Bool} {s s' : SvmState}
    (hP : pos.toNat + 500 < 2 ^ 64) (hM : market.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (h : openOrCheckPosition pos market owner progId may s = .ok () s') :
    readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
  have hDP : (AccountView.dataPtr pos).toNat = pos.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have eK : (AccountView.dataPtr pos + P_MARKET).toNat = pos.toNat + 128 := by
    rw [u64_add_toNat_noWrap (by rw [hDP]; have : P_MARKET.toNat = 40 := rfl; omega), hDP]; rfl
  have hKP : (AccountView.keyPtr market).toNat = market.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  unfold openOrCheckPosition rd wr AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  split at h
  · have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, z, hZ, h⟩ := hn
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k1, hK1, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, k2, hK2, h⟩ := hn
    replace h := SvmPeel.bind_rawLoadU64_ok h
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    clear h
    have K2 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [eK]; omega) hK2
    have C2 := (pubkeyCopy_ok_iff _ _ _ _ (by have h32 : UInt64.toNat 32 = 32 := rfl; unfold spansDisjoint; rw [eK, hKP, h32]; omega)
      (by rw [eK]; omega) (by rw [hKP]; omega)).mp hK2
    have eS0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eS1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have W : ∀ q : UInt64, q.toNat + 8 ≤ pos.toNat + 184 ∨ pos.toNat + 208 ≤ q.toNat → q.toNat + 8 ≤ 2 ^ 64 →
        s'.readU64 q = k2.readU64 q := by
      intro q hq hq8
      rw [hs, rd_wr_ne _ _ _ _ (by rw [eS1]; omega) hq8 (by rw [eS1]; omega),
        rd_wr_ne _ _ _ _ (by rw [eS0]; omega) hq8 (by rw [eS0]; omega)]
    have Fd : readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey k2 (AccountView.dataPtr pos + P_MARKET) :=
      pk_frame (fun j hj => W _ (by rw [pm_addr hP j hj]; omega) (by rw [pm_addr hP j hj]; omega))
    have Fs : readPubkey s' (AccountView.keyPtr market) = readPubkey k2 (AccountView.keyPtr market) :=
      pk_frame (fun j hj => W _ (by rw [key_addr8 hM j hj]; omega) (by rw [key_addr8 hM j hj]; omega))
    have Ks : readPubkey k2 (AccountView.keyPtr market) = readPubkey k1 (AccountView.keyPtr market) :=
      readPubkey_eq_of_mem_agree (by rw [hKP]; omega) (fun x hx => K2.2 x (by unfold inSpanNat at hx; rw [hKP] at hx; rw [eK]; omega))
    rw [Fd, Fs, Ks, C2, readPubkey_writePubkey_same _ _ _ (by rw [eK]; omega)]
  · replace h := (SvmPeel.bind_require_ok h).2
    obtain ⟨b, s1, hE, hR⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp hE
    unfold SolanaM.require at hR
    split at hR
    · rename_i hb
      simp only [SolanaM.pure] at hR
      cases hR
      exact of_decide_eq_true hb
    · simp [SolanaM.fail] at hR


/-- The clock read and interest update leave any word outside the market's accrual fields
    (last_ts at 104, borrows/reserves/index at 216..248 and 264..296) unchanged. -/
theorem front_q {market : AccountView} {now : UInt64} {s u1 u2 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hM : market.toNat + 500 < 2 ^ 64) (hsp : 128 ≤ s.stackSp.toNat)
    (q : UInt64) (hq : s.stackSp.toNat ≤ q.toNat) (hq8 : q.toNat + 16 ≤ 2 ^ 64)
    (hx : q.toNat + 8 ≤ market.toNat + 104 ∨ market.toNat + 300 ≤ q.toNat) :
    u2.readU64 q = s.readU64 q := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have y1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have y2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have y3 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have y4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have y5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have y6 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have y7 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  rw [FA.2.2 q (by have := FN.2.1; omega) hq8 (by unfold Apart; rw [y1]; omega)
    (by unfold Apart; rw [y2]; omega) (by unfold Apart; rw [y3]; omega) (by unfold Apart; rw [y4]; omega)
    (by unfold Apart; rw [y5]; omega) (by unfold Apart; rw [y6]; omega) (by unfold Apart; rw [y7]; omega)]
  exact FN.2.2 q hq (by omega)

theorem fq_pos {q : UInt64} {p m sp j : Nat} (hq : q.toNat = p + (128 + j)) (hj : j ≤ 24)
    (hP : p + 500 < 2 ^ 64) (hPM : p + 500 ≤ m ∨ m + 500 ≤ p) (hsp : sp ≤ p) :
    sp ≤ q.toNat ∧ q.toNat + 16 ≤ 2 ^ 64 ∧ (q.toNat + 8 ≤ m + 104 ∨ m + 300 ≤ q.toNat) := by
  omega

theorem fq_key {q : UInt64} {m sp j : Nat} (hq : q.toNat = m + (8 + j)) (hj : j ≤ 24)
    (hM : m + 500 < 2 ^ 64) (hsp : sp ≤ m) :
    sp ≤ q.toNat ∧ q.toNat + 16 ≤ 2 ^ 64 ∧ (q.toNat + 8 ≤ m + 104 ∨ m + 300 ≤ q.toNat) := by
  omega

theorem pm_ne {j k : Nat} (hj : j ≤ 24) (hk : 160 ≤ k) : 128 + j ≠ k := by omega
theorem key_ne {j k : Nat} (hj : j ≤ 24) (hk : 40 ≤ k) : 8 + j ≠ k := by omega

set_option maxHeartbeats 4000000 in
/-- A successful checkMarket reads magic MARKET_MAGIC on the market (same as InitOnce IO1). -/
theorem checkMarket_magic0 {market : AccountView} {progId : Ptr} {u : Unit} {s s' : SvmState}
    (h : checkMarket market progId s = .ok u s') :
    s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC := by
  unfold checkMarket rd AccountView.readDataU64 at h
  svm_peel_all h
  revert h
  unfold SolanaM.require
  split <;> intro h <;> simp_all

end Loanr.Proofs.OpenPos
