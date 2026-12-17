/-
  loanr proofs, part 42: the entry-to-exit links for Deposit and Liquidate, now also carrying
  the vault-key check proved from checkTokenAccounts (VaultKey.cta_key).
-/
import LoanrProofs.ShareKeepD
import LoanrProofs.ShareLiqEntry
import LoanrProofs.VaultKey
import LoanrProofs.Pin

namespace Loanr.Proofs.KeyLink
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.Liquidate Loanr.Proofs.LiquidateFinal Loanr.Proofs.LiquidateMath Loanr.Proofs.VaultKey

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- K1. handleDeposit_share_link_pre plus the proved vault-key check at the entry state. -/
theorem handleDeposit_share_link_key {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (m s0 t : SvmState) (now : UInt64) (u1 u2 u3 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧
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
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA0, hO, hOw, htot, fun _ _ _ _ => rfl, hT, n1, n2, n3, rfl⟩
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
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA0, hO, hOw, htot,
      fun hsp p hp hp16 => (mulDivDown_fr hsp hmd).1.2.2 p hp hp16, hT, n1, n2, n3, rfl⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- K2. handleLiquidate_math_pre plus the proved vault-key check for the repaid asset. -/
theorem handleLiquidate_math_key {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos : AccountView) (da ca : UInt8) (repayReq debt held sw : UInt64)
      (t s1 s2 m0 : SvmState) (now : UInt64) (u1 u2 u3 u4 u5 u6 u7 u8 : SvmState)
      (owner pS pU : AccountView) (pp : UInt64 × UInt64),
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      openOrCheckPosition pos market owner progId false u2 = .ok () u3 ∧
      openOrCheckPosition liqPos market owner progId true u3 = .ok () u4 ∧
      requireOwner liqPos owner u4 = .ok () u5 ∧
      refreshDebt market pos 0 u5 = .ok () u6 ∧ refreshDebt market pos 1 u6 = .ok () u7 ∧
      refreshDebt market liqPos ca u7 = .ok () u8 ∧
      requireLiquidatable market pos pS pU now u8 = .ok pp m0 ∧
      let shares := if sw ≤ held then sw else held
      let D := pos + (ABI.accDataOffset + posDebtOff da)
      let B := market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff da + R_CASH))
      let Q := pos + (ABI.accDataOffset + posSharesOff ca)
      let L := liqPos + (ABI.accDataOffset + posSharesOff ca)
      let t1 := t.writeU64 D (debt - repayReq)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) repayReq)
      let t3 := t2.writeU64 C (t2.readU64 C + repayReq)
      let t4 := t3.writeU64 Q (held - shares)
      (t2.readU64 C).toNat + repayReq.toNat < 2 ^ 64 ∧
      (t4.readU64 L).toNat + shares.toNat < 2 ^ 64 ∧
      s1 = t4.writeU64 L (t4.readU64 L + shares) ∧
      writeOffIfEmpty market pos s1 = .ok () s2 ∧
      (∃ (tokenProg liqDTok dMint dVault liq : AccountView),
        (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
        VaultKeyOK s market dVault liqDTok da ∧ tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s') ∧
      ((da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
        48 ≤ m0.stackSp.toNat → m0.stackSp.toNat ≤ market.toNat → m0.stackSp.toNat ≤ pos.toNat →
        (∀ p : UInt64, m0.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 → t.readU64 p = m0.readU64 p) ∧
        debt = t.readU64 D ∧
        repayReq.toNat ≤ (if debt.toNat * 5000 / 10000 = 0 then debt.toNat else debt.toNat * 5000 / 10000) ∧
        held = t.readU64 Q ∧
        ∃ (p0 p1 repayUsd seizeUsd seizeWanted totalShares assetsV : UInt64),
          repayUsd.toNat = repayReq.toNat * (if da == ASSET_SOL then p0 else p1).toNat / (unit da).toNat ∧
          seizeUsd.toNat = repayUsd.toNat * (BPS + liqBonusBps ca).toNat / BPS.toNat ∧
          seizeWanted.toNat = seizeUsd.toNat * (unit ca).toNat / (if ca == ASSET_SOL then p0 else p1).toNat ∧
          totalShares = t.readU64 (market + (ABI.accDataOffset + (reserveOff ca + R_SHARES))) ∧
          0 < totalShares.toNat ∧ 0 < assetsV.toNat ∧
          sw.toNat = seizeWanted.toNat * totalShares.toNat / assetsV.toNat) := by
  unfold handleLiquidate at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u2, hA0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u3, hO1, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u4, hO2, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u5, hOw, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u6, hR0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u7, hR1, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u8, hR2, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨dl, u9, hrd9, h⟩ := hn
  unfold rd AccountView.readDataU64 at hrd9
  obtain ⟨-, e9⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hrd9
  rw [e9] at h
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨p0, p1⟩, m0, hLq, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨debt, m0a, hr0, h⟩ := hn
  unfold rd AccountView.readDataU64 at hr0
  obtain ⟨hdebt, e0⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hr0
  rw [e0] at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨cm, m1, hcm, h⟩ := hn
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨hrep, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨ru, m2, hru, h⟩ := hn
  unfold usdValue at hru
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨su, m3, hsu, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨swn, m4, hswn, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨ts, m4a, hts, h⟩ := hn
  unfold rd AccountView.readDataU64 at hts
  obtain ⟨hts', e4⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hts
  rw [e4] at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨A, m4b, hA, h⟩ := hn
  obtain ⟨e4b, -⟩ := totalAssets_ok hA
  rw [e4b] at h
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨hpos, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨held, m4c, hh, h⟩ := hn
  unfold rd AccountView.readDataU64 at hh
  obtain ⟨hheld, e4c⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hh
  rw [e4c] at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨sw, t, hsw, h⟩ := hn
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨hshpos, h⟩ := hn
  try dsimp only at h
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, s2, hW, h⟩ := hn
  refine ⟨_, _, _, _, _, _, _, _, _, t, _, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, _, _, _, _, hN, hA0, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, rfl, hW, ⟨_, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl, rfl⟩, cta_key (by assumption) (by assumption), h⟩, ?_⟩
  intro hda hca hM hP hsp hspM hspP
  -- stack frames through the five mulDivDown calls
  have F1 := mulDivDown_fr (by omega) hcm
  have F2 := mulDivDown_fr (by have := F1.1.1; omega) hru
  have F3 := mulDivDown_fr (by have := F1.1.1; have := F2.1.1; omega) hsu
  have F4 := mulDivDown_fr (by have := F1.1.1; have := F2.1.1; have := F3.1.1; omega) hswn
  have F5 := mulDivDown_fr (by have := F1.1.1; have := F2.1.1; have := F3.1.1; have := F4.1.1; omega) hsw
  have G := Fr.trans (Fr.trans (Fr.trans (Fr.trans F1.1 F2.1) F3.1) F4.1) F5.1
  have G4 := F5.1
  have rdT : ∀ p : UInt64, m0.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 → t.readU64 p = m0.readU64 p :=
    fun p hp hp16 => G.2.2 p hp hp16
  have rdT4 : ∀ p : UInt64, m0.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 → t.readU64 p = m4.readU64 p :=
    fun p hp hp16 => G4.2.2 p (by
      have := (Fr.trans (Fr.trans (Fr.trans F1.1 F2.1) F3.1) F4.1).2.1; omega) hp16
  obtain ⟨aD, bD⟩ := addr_small _ _ hP (offD _ hda)
  obtain ⟨aQ, bQ⟩ := addr_small _ _ hP (offQ _ hca)
  obtain ⟨aS, bS⟩ := addr_small _ _ hM (offS _ hca)
  refine ⟨rdT, ?_, ?_, ?_, p0, p1, ru, su, swn, ts, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdebt, rdT _ (by omega) (by omega)]
  · have hc := (F1.2.2)
    have hr := of_decide_eq_true hrep
    have h5 : (CLOSE_FACTOR_BPS).toNat = 5000 := rfl
    have h10 : (BPS).toNat = 10000 := rfl
    rw [h5, h10] at hc
    by_cases hz : cm = 0
    · have hz' : debt.toNat * 5000 / 10000 = 0 := by rw [← hc, hz]; rfl
      rw [if_pos hz']
      rw [if_pos (by simp [hz])] at hr
      exact UInt64.le_iff_toNat_le.mp hr
    · have hz' : ¬ debt.toNat * 5000 / 10000 = 0 := by
        intro e; apply hz; apply UInt64.toNat_inj.mp; rw [hc, e]; rfl
      rw [if_neg hz']
      rw [if_neg (by simp [hz])] at hr
      rw [← hc]; exact UInt64.le_iff_toNat_le.mp hr
  · rw [hheld, rdT4 _ (by omega) (by omega)]
  · exact F2.2.2
  · exact F3.2.2
  · exact F4.2.2
  · rw [hts', rdT4 _ (by omega) (by omega)]
  · have := of_decide_eq_true (Bool.and_eq_true_iff.mp hpos).1
    exact UInt64.lt_iff_toNat_lt.mp this
  · have := of_decide_eq_true (Bool.and_eq_true_iff.mp hpos).2
    exact UInt64.lt_iff_toNat_lt.mp this
  · exact F5.2.2

end Loanr.Proofs.KeyLink
