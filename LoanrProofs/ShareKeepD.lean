/-
  loanr proofs, part 37: Deposit from entry to exit as one share-ledger step: the pre-phase
  (clock, interest update, position check that may open, owner check) is linked to D4/D5.
-/
import LoanrProofs.ShareDeposit
import LoanrProofs.OpenPos
import LoanrProofs.Pin

namespace Loanr.Proofs.ShareKeepD
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.Pin
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- D4' (D4 with its pre-phase kept): as D4, plus the chain from the entry state s to m. -/
theorem handleDeposit_share_link_pre_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (m s0 t : SvmState) (now : UInt64) (u1 u2 u3 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      openOrCheckPosition pos market user progId true u2 = .ok () u3 ∧
      requireOwner pos user u3 = .ok () m ∧
      total = m.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) ∧
      (8 ≤ m.stackSp.toNat → ∀ p : UInt64, m.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 →
        s0.readU64 p = m.readU64 p) ∧
      tokenTransferChecked tokenProg userTok mint vault user amount (decimals a) s0 = .ok () t ∧
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let S := market + (ABI.accDataOffset + (reserveOff a + R_SHARES))
      let Q := pos + (ABI.accDataOffset + posSharesOff a)
      let t1 := t.writeU64 C (t.readU64 C + amount)
      let t2 := t1.writeU64 S (total + shares)
      (t.readU64 C).toNat + amount.toNat < 2 ^ 64 ∧
      total.toNat + shares.toNat < 2 ^ 64 ∧
      (t2.readU64 Q).toNat + shares.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 Q (t2.readU64 Q + shares)) := by
  unfold handleDeposit at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u2, hA0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u3, hO, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, m, hOw, h⟩ := hn
  unfold rd AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨tot, m1, hrd, h⟩ := hn
  try unfold rd AccountView.readDataU64 at hrd
  obtain ⟨htot, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hrd
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨A, m2, hA, h⟩ := hn
  obtain ⟨rfl, -⟩ := totalAssets_ok hA
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨na, m3, hc, h⟩ := hn
  obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
  split at h
  · obtain ⟨sh, m4, hp, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hp
    have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold wr AccountView.writeDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v1, u1, hc1, h⟩ := hn
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v2, u2, hc2, h⟩ := hn
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v3, u3, hc3, h⟩ := hn
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, hN, hA0, hO, hOw, htot, fun _ _ _ _ => rfl, hT, n1, n2, n3, rfl⟩
  · obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨sh, m4, hmd, h⟩ := hn
    have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold wr AccountView.writeDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v1, u1, hc1, h⟩ := hn
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v2, u2, hc2, h⟩ := hn
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v3, u3, hc3, h⟩ := hn
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, hN, hA0, hO, hOw, htot,
      fun hsp p hp hp16 => (mulDivDown_fr hsp hmd).1.2.2 p hp hp16, hT, n1, n2, n3, rfl⟩

theorem handleDeposit_share_link_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (m s0 t : SvmState) (now : UInt64) (u1 u2 u3 : SvmState),
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      openOrCheckPosition pos market user progId true u2 = .ok () u3 ∧
      requireOwner pos user u3 = .ok () m ∧
      total = m.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) ∧
      (8 ≤ m.stackSp.toNat → ∀ p : UInt64, m.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 →
        s0.readU64 p = m.readU64 p) ∧
      tokenTransferChecked tokenProg userTok mint vault user amount (decimals a) s0 = .ok () t ∧
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let S := market + (ABI.accDataOffset + (reserveOff a + R_SHARES))
      let Q := pos + (ABI.accDataOffset + posSharesOff a)
      let t1 := t.writeU64 C (t.readU64 C + amount)
      let t2 := t1.writeU64 S (total + shares)
      (t.readU64 C).toNat + amount.toNat < 2 ^ 64 ∧
      total.toNat + shares.toNat < 2 ^ 64 ∧
      (t2.readU64 Q).toNat + shares.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 Q (t2.readU64 Q + shares) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t, now, u1, u2, u3, -, H⟩ := handleDeposit_share_link_pre_pin h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t, now, u1, u2, u3, H⟩

set_option maxHeartbeats 4000000 in
/-- DP1. Deposit's pre-phase (clock, interest update, position check that may open, owner
    check): the stack pointer drops by at most 104 bytes; both reserves' total shares are
    unchanged; and the position's shares in both reserves are either unchanged or (when the
    position is opened here) both 0. -/
theorem dep_pre {market pos owner : AccountView} {progId : Ptr} {now : UInt64}
    {s u1 u2 u3 m : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId true u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () m)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 128 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s.stackSp.toNat - 104 ≤ m.stackSp.toNat ∧ m.stackSp.toNat ≤ s.stackSp.toNat ∧
    m.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) ∧
    m.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) ∧
    ((m.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) =
        s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) ∧
      m.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) =
        s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))) ∨
     (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
      m.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = 0 ∧
      m.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = 0)) := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eW := pure_state hOw
  subst eW
  have y1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have y2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have y3 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have y4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have y5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have y6 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have y7 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have q0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have q1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  have s0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
  have s1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
  have frameA : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      u2.readU64 q = s.readU64 q := fun q hq hq16 a1 a2 a3 a4 a5 a6 a7 => by
    rw [FA.2.2 q (by have := FN.2.1; omega) hq16 a1 a2 a3 a4 a5 a6 a7]
    exact FN.2.2 q hq hq16
  have mS0 := frameA _ (by rw [s0]; omega) (by rw [s0]; omega) (by unfold Apart; rw [s0, y1]; omega) (by unfold Apart; rw [s0, y2]; omega) (by unfold Apart; rw [s0, y3]; omega) (by unfold Apart; rw [s0, y4]; omega) (by unfold Apart; rw [s0, y5]; omega) (by unfold Apart; rw [s0, y6]; omega) (by unfold Apart; rw [s0, y7]; omega)
  have mS1 := frameA _ (by rw [s1]; omega) (by rw [s1]; omega) (by unfold Apart; rw [s1, y1]; omega) (by unfold Apart; rw [s1, y2]; omega) (by unfold Apart; rw [s1, y3]; omega) (by unfold Apart; rw [s1, y4]; omega) (by unfold Apart; rw [s1, y5]; omega) (by unfold Apart; rw [s1, y6]; omega) (by unfold Apart; rw [s1, y7]; omega)
  rcases openOrCheck_true_cases hP hO with e | ⟨mz, esp, z0, z1, fr⟩
  · subst e
    refine ⟨by have := FA.1; have := FN.1; omega, by have := FA.2.1; have := FN.2.1; omega, mS0, mS1, Or.inl ⟨?_, ?_⟩⟩
    · exact frameA _ (by rw [q0]; omega) (by rw [q0]; omega) (by unfold Apart; rw [q0, y1]; omega) (by unfold Apart; rw [q0, y2]; omega) (by unfold Apart; rw [q0, y3]; omega) (by unfold Apart; rw [q0, y4]; omega) (by unfold Apart; rw [q0, y5]; omega) (by unfold Apart; rw [q0, y6]; omega) (by unfold Apart; rw [q0, y7]; omega)
    · exact frameA _ (by rw [q1]; omega) (by rw [q1]; omega) (by unfold Apart; rw [q1, y1]; omega) (by unfold Apart; rw [q1, y2]; omega) (by unfold Apart; rw [q1, y3]; omega) (by unfold Apart; rw [q1, y4]; omega) (by unfold Apart; rw [q1, y5]; omega) (by unfold Apart; rw [q1, y6]; omega) (by unfold Apart; rw [q1, y7]; omega)
  · refine ⟨by rw [esp]; have := FA.1; have := FN.1; omega, by rw [esp]; have := FA.2.1; have := FN.2.1; omega,
      ?_, ?_, Or.inr ⟨?_, z0, z1⟩⟩
    · rw [fr _ (by rw [s0]; omega) (by rw [s0]; omega)]; exact mS0
    · rw [fr _ (by rw [s1]; omega) (by rw [s1]; omega)]; exact mS1
    ·
      have eMg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
      have ym0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
      have ym1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have ym2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
      have ym3 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
      have ym4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have ym5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
      have ym6 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
      rw [← frameA _ (by rw [eMg]; omega) (by rw [eMg]; omega) (by unfold Apart; rw [ym0, eMg]; omega) (by unfold Apart; rw [ym1, eMg]; omega) (by unfold Apart; rw [ym2, eMg]; omega) (by unfold Apart; rw [ym3, eMg]; omega) (by unfold Apart; rw [ym4, eMg]; omega) (by unfold Apart; rw [ym5, eMg]; omega) (by unfold Apart; rw [ym6, eMg]; omega)]
      exact mz

set_option maxHeartbeats 8000000 in
/-- Deposit leaves the market's two stored vault keys unchanged. -/
theorem dep_keys {market pos tokenProg userTok mint vault user : AccountView} {progId : Ptr} {a : UInt8}
    {amount total shares now v : UInt64} {s s' m s0 t u1 u2 u3 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market user progId true u2 = .ok () u3)
    (hOw : requireOwner pos user u3 = .ok () m)
    (hfr : 8 ≤ m.stackSp.toNat → ∀ p : UInt64, m.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 →
        s0.readU64 p = m.readU64 p)
    (hT : tokenTransferChecked tokenProg userTok mint vault user amount (decimals a) s0 = .ok () t)
    (hs : s' = ((t.writeU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH)))
        (t.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) + amount)).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) (total + shares)).writeU64
        (pos + (ABI.accDataOffset + posSharesOff a)) v)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hdisj : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat)
    (hVM : vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat)
    (hUM : userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat)
    (hPre : TransferInPre s0 tokenProg userTok mint vault user)
    (hsp : 200 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    KeysSame s s' market := by
  have PRE := dep_pre hN hA hO hOw hM hP hdisj (by omega) hspM hspP
  have hsp8 : 8 ≤ m.stackSp.toNat := by have := PRE.1; omega
  have hmM : m.stackSp.toNat ≤ market.toNat := by have := PRE.2.1; omega
  have TF2 := (transfer_in_facts hPre hT).2
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eW := pure_state hOw
  subst eW
  have y1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have y2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have y3 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have y4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have y5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have y6 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have y7 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  refine keysSame_of hM (fun q n hn hq => ?_)
  have e2 : u2.readU64 q = s.readU64 q := by
    rw [FA.2.2 q (by have := FN.2.1; omega) (by omega) (by unfold Apart; rw [y1]; omega)
      (by unfold Apart; rw [y2]; omega) (by unfold Apart; rw [y3]; omega) (by unfold Apart; rw [y4]; omega)
      (by unfold Apart; rw [y5]; omega) (by unfold Apart; rw [y6]; omega) (by unfold Apart; rw [y7]; omega)]
    exact FN.2.2 q (by omega) (by omega)
  have front : m.readU64 q = s.readU64 q := by
    rcases openOrCheck_true_cases hP hO with e | ⟨-, -, -, -, fr⟩
    · rw [e]; exact e2
    · rw [fr q (by omega) (by omega)]; exact e2
  have mid : t.readU64 q = m.readU64 q := by
    rw [TF2 q (by omega) (by omega) (by omega) (by omega), hfr hsp8 q (by omega) (by omega)]
  rcases ha with rfl | rfl
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by omega) (by rw [hQ]; omega),
      rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by omega) (by rw [hS]; omega),
      rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by omega) (by rw [hC]; omega), mid, front]
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by omega) (by rw [hQ]; omega),
      rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by omega) (by rw [hS]; omega),
      rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by omega) (by rw [hC]; omega), mid, front]

set_option maxHeartbeats 8000000 in
/-- D6 (ledger step "deposit", entry to exit). Every successful Deposit, from the entry state
    s to the final state s': the reserve's total shares grow by exactly the minted shares and
    the other reserve's total is unchanged; and either (position already open) the position's
    shares in this asset grow by exactly the minted shares and its other-asset shares are
    unchanged, or (position opened by this Deposit) its shares in this asset are exactly the
    minted shares and its other-asset shares are 0. Hypotheses: as D5, with the stack facts
    at entry instead (200+ bytes of stack, stack below the market and the position). -/
theorem handleDeposit_shares_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (shares : UInt64)
      (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      ((fld s' market a R_SHARES = fld s market a R_SHARES + shares.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
        s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
          s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES)))) ∧
      (((s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat + shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∨
       (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat = shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = 0))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC) ∧ KeysSame s s' market) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t,
    now, u1, u2, u3, hPin, hN, hA, hO, hOw, htot, hfr, hT, n1, n2, n3, hs⟩ := handleDeposit_share_link_pre_pin h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, hPin, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hUP hPre hsp hspM hspP
  refine ⟨?_, dep_keys hN hA hO hOw hfr hT hs ha hM hP hdisj hML hVM hUM hPre hsp hspM hspP⟩
  have PRE := dep_pre hN hA hO hOw hM hP hdisj (by omega) hspM hspP
  have hsp8 : 8 ≤ m.stackSp.toNat := by have := PRE.1; omega
  have hmM : m.stackSp.toNat ≤ market.toNat := by have := PRE.2.1; omega
  have hmP : m.stackSp.toNat ≤ pos.toNat := by have := PRE.2.1; omega
  have TF2 := (transfer_in_facts hPre hT).2
  have p_mg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
  have mgU3 := openOrCheck_magic hP hO
  have mgM : m.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
    have e := pure_state hOw
    subst e
    exact mgU3
  have mgS0 : s0.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
    rw [hfr hsp8 _ (by rw [p_mg]; omega) (by rw [p_mg]; omega)]; exact mgM
  have mgT : t.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
    rw [TF2 _ (by rw [p_mg]; omega) (by rw [p_mg]; omega) (by rw [p_mg]; omega) (by rw [p_mg]; omega)]; exact mgS0
  refine ⟨?_, ?_⟩
  rotate_left
  · try dsimp only at hs
    rcases ha with rfl | rfl
    · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
      have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
      rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by rw [p_mg]; omega) (by rw [hQ, p_mg]; omega),
        rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by rw [p_mg]; omega) (by rw [hS, p_mg]; omega),
        rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by rw [p_mg]; omega) (by rw [hC, p_mg]; omega)]
      exact mgT
    · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
      have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
      rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by rw [p_mg]; omega) (by rw [hQ, p_mg]; omega),
        rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by rw [p_mg]; omega) (by rw [hS, p_mg]; omega),
        rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by rw [p_mg]; omega) (by rw [hC, p_mg]; omega)]
      exact mgT
  rcases ha with rfl | rfl
  ·
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hSo := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQo := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨-, k2, k3⟩ := core
    rw [← hs] at k2 k3
    have eQ := TF2 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have fQ := hfr hsp8 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega)
    have post : ∀ q : UInt64, m.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ q.toNat →
        (q.toNat + 8 ≤ userTok.toNat ∨ userTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ vault.toNat ∨ vault.toNat + 253 ≤ q.toNat) →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) q →
        s'.readU64 q = m.readU64 q := by
      intro q hq hq16 hqL tS tD aC aS aQ
      unfold Apart at aC aS aQ
      rw [hs]
      rw [rd_wr_ne _ _ _ _ (by omega) (by omega) aQ, rd_wr_ne _ _ _ _ (by omega) (by omega) aS,
        rd_wr_ne _ _ _ _ (by omega) (by omega) aC, TF2 q hqL (by omega) tS tD, hfr hsp8 q hq hq16]
    have oS := post _ (by rw [hSo]; omega) (by rw [hSo]; omega) (by rw [hSo]; omega) (by rw [hSo]; omega)
      (by rw [hSo]; omega) (by unfold Apart; rw [hSo, hC]; omega) (by unfold Apart; rw [hSo, hS]; omega)
      (by unfold Apart; rw [hSo, hQ]; omega)
    have oQ := post _ (by rw [hQo]; omega) (by rw [hQo]; omega) (by rw [hQo]; omega) (by rw [hQo]; omega)
      (by rw [hQo]; omega) (by unfold Apart; rw [hQo, hC]; omega) (by unfold Apart; rw [hQo, hS]; omega)
      (by unfold Apart; rw [hQo, hQ]; omega)
    have mainS : fld s' market (0:UInt8) R_SHARES = fld s market (0:UInt8) R_SHARES + shares.toNat := by
      unfold fld; rw [k2, htot, PRE.2.2.1]
    have mainQ : (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat =
        (m.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat + shares.toNat := by
      rw [k3, eQ, fQ]
    refine ⟨mainS, ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · exact absurd rfl hne
      · rw [oS]; exact PRE.2.2.2.1
    · rcases PRE.2.2.2.2 with ⟨e0, e1⟩ | ⟨mz, e0, e1⟩
      · left
        refine ⟨by rw [mainQ, e0], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [oQ, e1]
      · right
        refine ⟨mz, by rw [mainQ, e0]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [oQ, e1]
  ·
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hSo := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQo := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨-, k2, k3⟩ := core
    rw [← hs] at k2 k3
    have eQ := TF2 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have fQ := hfr hsp8 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega)
    have post : ∀ q : UInt64, m.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ q.toNat →
        (q.toNat + 8 ≤ userTok.toNat ∨ userTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ vault.toNat ∨ vault.toNat + 253 ≤ q.toNat) →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) q →
        s'.readU64 q = m.readU64 q := by
      intro q hq hq16 hqL tS tD aC aS aQ
      unfold Apart at aC aS aQ
      rw [hs]
      rw [rd_wr_ne _ _ _ _ (by omega) (by omega) aQ, rd_wr_ne _ _ _ _ (by omega) (by omega) aS,
        rd_wr_ne _ _ _ _ (by omega) (by omega) aC, TF2 q hqL (by omega) tS tD, hfr hsp8 q hq hq16]
    have oS := post _ (by rw [hSo]; omega) (by rw [hSo]; omega) (by rw [hSo]; omega) (by rw [hSo]; omega)
      (by rw [hSo]; omega) (by unfold Apart; rw [hSo, hC]; omega) (by unfold Apart; rw [hSo, hS]; omega)
      (by unfold Apart; rw [hSo, hQ]; omega)
    have oQ := post _ (by rw [hQo]; omega) (by rw [hQo]; omega) (by rw [hQo]; omega) (by rw [hQo]; omega)
      (by rw [hQo]; omega) (by unfold Apart; rw [hQo, hC]; omega) (by unfold Apart; rw [hQo, hS]; omega)
      (by unfold Apart; rw [hQo, hQ]; omega)
    have mainS : fld s' market (1:UInt8) R_SHARES = fld s market (1:UInt8) R_SHARES + shares.toNat := by
      unfold fld; rw [k2, htot, PRE.2.2.2.1]
    have mainQ : (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat =
        (m.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat + shares.toNat := by
      rw [k3, eQ, fQ]
    refine ⟨mainS, ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · rw [oS]; exact PRE.2.2.1
      · exact absurd rfl hne
    · rcases PRE.2.2.2.2 with ⟨e0, e1⟩ | ⟨mz, e0, e1⟩
      · left
        refine ⟨by rw [mainQ, e1], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [oQ, e0]
        · exact absurd rfl hne
      · right
        refine ⟨mz, by rw [mainQ, e1]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [oQ, e0]
        · exact absurd rfl hne

theorem handleDeposit_shares_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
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
      (fld s' market a R_SHARES = fld s market a R_SHARES + shares.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
        s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
          s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES)))) ∧
      (((s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat + shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∨
       (s.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat = shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) = 0))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, -, H⟩ := handleDeposit_shares_entry_pin h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, s0, fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 => (H x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).1⟩

end Loanr.Proofs.ShareKeepD
