/-
  loanr proofs, part 38: Liquidate from the start of the instruction to the end, as one
  share-ledger step "move" (with the opened-liquidator case), other asset untouched.
-/
import LoanrProofs.LiquidateMath
import LoanrProofs.ShareLiquidate
import LoanrProofs.OpenPos
import LoanrProofs.Pin

namespace Loanr.Proofs.ShareLiqEntry
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.SolvencySource Loanr.Proofs.Accrue
open Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.LiquidateMath Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem handleLiquidate_math_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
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
        tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s') ∧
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
  refine ⟨_, _, _, _, _, _, _, _, _, t, _, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, _, _, _, _, hN, hA0, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, rfl, hW, ⟨_, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl, rfl⟩, h⟩, ?_⟩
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


set_option maxHeartbeats 8000000 in
/-- L5' (L5 with its pre-phase kept, t linked to m0, and a frame from t to the final state). -/
theorem handleLiquidate_share_step_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq debt held sw : UInt64) (t s1 s2 m0 : SvmState)
      (now : UInt64) (u1 u2 u3 u4 u5 u6 u7 u8 : SvmState) (owner pS pU : AccountView) (pp : UInt64 × UInt64),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      openOrCheckPosition pos market owner progId false u2 = .ok () u3 ∧
      openOrCheckPosition liqPos market owner progId true u3 = .ok () u4 ∧
      requireOwner liqPos owner u4 = .ok () u5 ∧
      refreshDebt market pos 0 u5 = .ok () u6 ∧ refreshDebt market pos 1 u6 = .ok () u7 ∧
      refreshDebt market liqPos ca u7 = .ok () u8 ∧
      requireLiquidatable market pos pS pU now u8 = .ok pp m0 ∧
      ((da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
      (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat → ACC_MEM_LO.toNat ≤ liqPos.toNat →
      (liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat) →
      (dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat) →
      TransferInPre s2 tokenProg liqDTok dMint dVault liq →
      48 ≤ m0.stackSp.toNat → m0.stackSp.toNat ≤ market.toNat → m0.stackSp.toNat ≤ pos.toNat →
      let shares := if sw ≤ held then sw else held
      (∀ p : UInt64, m0.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 → t.readU64 p = m0.readU64 p) ∧
      (∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        (q.toNat + 8 ≤ liqDTok.toNat ∨ liqDTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ dVault.toNat ∨ dVault.toNat + 253 ≤ q.toNat) →
        Apart (pos + (ABI.accDataOffset + posDebtOff da)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_CASH))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (liqPos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
        s'.readU64 q = t.readU64 q) ∧
      shares.toNat ≤ (t.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat =
        (t.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat - shares.toNat ∧
      (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
        (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
      fld s' market ca R_SHARES = fld t market ca R_SHARES) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, owner, pS, pU, pp,
    hN, hA0, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, hs, hW,
    ⟨tokenProg, liqDTok, dMint, dVault, liq, hPin, hT⟩, hX⟩ := handleLiquidate_math_pre h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, held, sw,
    t, s1, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, owner, pS, pU, pp,
    hPin, hN, hA0, hO1, hO2, hOw, hR0, hR1, hR2, hLq, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP shares
  obtain ⟨rdT, -, -, hheld, -⟩ := hX hda hca hM hP hsp hspM hspP
  clear hX
  have post := fun q hq hq16 hs hd hw => liq_post_read hM hP hW hPre hT q hq hq16 hs hd hw
  have tfr : ∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      (q.toNat + 8 ≤ liqDTok.toNat ∨ liqDTok.toNat + 253 ≤ q.toNat) →
      (q.toNat + 8 ≤ dVault.toNat ∨ dVault.toNat + 253 ≤ q.toNat) →
      Apart (pos + (ABI.accDataOffset + posDebtOff da)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff da + R_CASH))) q →
      Apart (pos + (ABI.accDataOffset + posSharesOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSharesOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      s'.readU64 q = t.readU64 q := by
    intro q hq hq16 ht hv xD xB xC xQ xL w1 w2 w3 w4 w5 w6
    rw [post q hq hq16 ht hv (Or.inr ⟨w1, w2, w3, w4, w5, w6⟩), hs]
    obtain ⟨bD, -⟩ := addr_small _ _ hP (offD _ hda)
    obtain ⟨bQ, -⟩ := addr_small _ _ hP (offQ _ hca)
    obtain ⟨bL, -⟩ := addr_small _ _ hL (offQ _ hca)
    have oD := offD _ hda
    have oQ := offQ _ hca
    have oB : (ABI.accDataOffset + (reserveOff da + R_BORROWS)).toNat ≤ 400 := by
      rcases hda with rfl | rfl <;> decide
    have oC : (ABI.accDataOffset + (reserveOff da + R_CASH)).toNat ≤ 400 := by
      rcases hda with rfl | rfl <;> decide
    obtain ⟨bB, -⟩ := addr_small _ _ hM oB
    obtain ⟨bC, -⟩ := addr_small _ _ hM oC
    unfold Apart at xD xB xC xQ xL
    rw [rd_wr_ne _ _ _ _ (by omega) (by omega) xL, rd_wr_ne _ _ _ _ (by omega) (by omega) xQ,
      rd_wr_ne _ _ _ _ (by omega) (by omega) xC, rd_wr_ne _ _ _ _ (by omega) (by omega) xB,
      rd_wr_ne _ _ _ _ (by omega) (by omega) xD]
  clear hW hT hPre
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    have r3 : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = held - shares ∧
        (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat = (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat + shares.toNat ∧
        fld s' market (0:UInt8) R_SHARES = fld t market (0:UInt8) R_SHARES :=
      ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7]⟩
    obtain ⟨q1, q2, q3⟩ := r3
    have hle : shares ≤ held := by
      show (if sw ≤ held then sw else held) ≤ held
      split
      · assumption
      · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
    have hle' := UInt64.le_iff_toNat_le.mp hle
    refine ⟨rdT, tfr, by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    have r3 : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = held - shares ∧
        (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat = (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat + shares.toNat ∧
        fld s' market (1:UInt8) R_SHARES = fld t market (1:UInt8) R_SHARES :=
      ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7]⟩
    obtain ⟨q1, q2, q3⟩ := r3
    have hle : shares ≤ held := by
      show (if sw ≤ held then sw else held) ≤ held
      split
      · assumption
      · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
    have hle' := UInt64.le_iff_toNat_le.mp hle
    refine ⟨rdT, tfr, by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    have r3 : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = held - shares ∧
        (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat = (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))).toNat + shares.toNat ∧
        fld s' market (0:UInt8) R_SHARES = fld t market (0:UInt8) R_SHARES :=
      ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7]⟩
    obtain ⟨q1, q2, q3⟩ := r3
    have hle : shares ≤ held := by
      show (if sw ≤ held then sw else held) ≤ held
      split
      · assumption
      · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
    have hle' := UInt64.le_iff_toNat_le.mp hle
    refine ⟨rdT, tfr, by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    have r3 : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = held - shares ∧
        (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat = (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))).toNat + shares.toNat ∧
        fld s' market (1:UInt8) R_SHARES = fld t market (1:UInt8) R_SHARES :=
      ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7]⟩
    obtain ⟨q1, q2, q3⟩ := r3
    have hle : shares ≤ held := by
      show (if sw ≤ held then sw else held) ≤ held
      split
      · assumption
      · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
    have hle' := UInt64.le_iff_toNat_le.mp hle
    refine ⟨rdT, tfr, by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩


theorem qgeA {q : UInt64} {B j x : Nat} (hq : q.toNat = B + j) (h : x ≤ B) : x ≤ q.toNat := by omega
theorem q16A {q : UInt64} {B j : Nat} (hq : q.toNat = B + j) (hB : B + 500 < 2 ^ 64) (hj : j ≤ 400) :
    q.toNat + 16 ≤ 2 ^ 64 := by omega
theorem farA {q : UInt64} {B j l : Nat} (hq : q.toNat = B + j) (h : l + 500 ≤ B ∨ B + 500 ≤ l) (hj : j ≤ 400) :
    q.toNat + 8 ≤ l + 88 ∨ l + 216 ≤ q.toNat := by omega

set_option maxHeartbeats 4000000 in
/-- LP1. Liquidate's front: clock, interest update, position check (no open), liquidator
    position check (may open). Reads clear of the liquidator position's data are unchanged
    (from the entry state); and either nothing in that data changed too, or the liquidator
    position was opened and holds 0 shares in both assets. -/
theorem liq_front {market pos liqPos owner : AccountView} {progId : Ptr} {now : UInt64}
    {s u1 u2 u3 u4 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO1 : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hO2 : openOrCheckPosition liqPos market owner progId true u3 = .ok () u4)
    (hM : market.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hsp : 128 ≤ s.stackSp.toNat)
    (hLM : liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat)
    (hspL : s.stackSp.toNat ≤ liqPos.toNat) :
    s.stackSp.toNat - 104 ≤ u4.stackSp.toNat ∧ u4.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      u4.readU64 q = s.readU64 q) ∧
    ((∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      u4.readU64 q = s.readU64 q) ∨
     (s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
      u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = 0 ∧
      u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = 0)) := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eO := openOrCheck_false_state hO1
  rw [eO] at hO2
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
  rcases openOrCheck_true_cases hL hO2 with e | ⟨mz, esp, z0, z1, fr⟩
  · subst e
    exact ⟨by have := FA.1; have := FN.1; omega, by have := FA.2.1; have := FN.2.1; omega,
      fun q hq hq16 a1 a2 a3 a4 a5 a6 a7 _ => frameA q hq hq16 a1 a2 a3 a4 a5 a6 a7, Or.inl frameA⟩
  · refine ⟨by rw [esp]; have := FA.1; have := FN.1; omega, by rw [esp]; have := FA.2.1; have := FN.2.1; omega,
      fun q hq hq16 a1 a2 a3 a4 a5 a6 a7 hfar => ?_, Or.inr ⟨?_, z0, z1⟩⟩
    · rw [fr q hfar (by omega)]
      exact frameA q hq hq16 a1 a2 a3 a4 a5 a6 a7
    ·
      have eMg := addr_eq liqPos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
      have ym0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
      have ym1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have ym2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
      have ym3 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
      have ym4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have ym5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
      have ym6 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
      rw [← frameA _ (by rw [eMg]; omega) (by rw [eMg]; omega) (apX ym0 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym1 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym2 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym3 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym4 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym5 eMg (Or.symm hLM) (by decide) (by decide)) (apX ym6 eMg (Or.symm hLM) (by decide) (by decide))]
      exact mz

set_option maxHeartbeats 4000000 in
/-- LP2. Liquidate's middle: owner check, three debt refreshes, liquidation check. -/
theorem liq_mid {market pos liqPos owner pS pU : AccountView} {ca : UInt8} {now : UInt64}
    {pp : UInt64 × UInt64} {u4 u5 u6 u7 u8 m0 : SvmState}
    (hOw : requireOwner liqPos owner u4 = .ok () u5)
    (hR0 : refreshDebt market pos 0 u5 = .ok () u6) (hR1 : refreshDebt market pos 1 u6 = .ok () u7)
    (hR2 : refreshDebt market liqPos ca u7 = .ok () u8)
    (hLq : requireLiquidatable market pos pS pU now u8 = .ok pp m0)
    (hsp : 200 ≤ u4.stackSp.toNat)
    (hD0 : (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS0 : (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hD1 : (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS1 : (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hDc : (liqPos + (ABI.accDataOffset + posDebtOff ca)).toNat + 8 ≤ 2 ^ 64)
    (hSc : (liqPos + (ABI.accDataOffset + posSnapOff ca)).toNat + 8 ≤ 2 ^ 64) :
    u4.stackSp.toNat - 120 ≤ m0.stackSp.toNat ∧ m0.stackSp.toNat ≤ u4.stackSp.toNat ∧
    ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      m0.readU64 q = u4.readU64 q := by
  have eW := pure_state hOw
  rw [eW] at hR0
  have F0 := refreshDebt_fr (by omega) hD0 hS0 hR0
  have F1 := refreshDebt_fr (by have := F0.1; omega) hD1 hS1 hR1
  have F2 := refreshDebt_fr (by have := F1.1; have := F0.1; omega) hDc hSc hR2
  have G := requireLiquidatable_fr (by have := F2.1; have := F1.1; have := F0.1; omega) hLq
  refine ⟨by have := G.1; have := F2.1; have := F1.1; have := F0.1; omega,
    by have := G.2.1; have := F2.2.1; have := F1.2.1; have := F0.2.1; omega, ?_⟩
  intro q hq hq16 a1 a2 a3 a4 a5 a6
  rw [G.2.2 q (by have := F2.2.1; have := F1.2.1; have := F0.2.1; omega) hq16,
    F2.2.2 q (by have := F1.2.1; have := F0.2.1; omega) hq16 a5 a6,
    F1.2.2 q (by have := F0.2.1; omega) hq16 a3 a4,
    F0.2.2 q hq hq16 a1 a2]


theorem mx_same {X q : UInt64} {a j k : Nat} (hX : X.toNat = a + j) (hq : q.toNat = a + k)
    (h : j + 8 ≤ k ∨ k + 8 ≤ j) : Apart X q := by unfold Apart; omega
theorem mx_far {X q : UInt64} {a b j k : Nat} (hX : X.toNat = a + j) (hq : q.toNat = b + k)
    (h : a + 500 ≤ b ∨ b + 500 ≤ a) (hj : j ≤ 400) (hk : k ≤ 400) : Apart X q := by unfold Apart; omega
theorem mx_tok {q T : UInt64} {a k : Nat} (hq : q.toNat = a + k)
    (h : T.toNat + 500 ≤ a ∨ a + 500 ≤ T.toNat) (hk : k ≤ 200) :
    q.toNat + 8 ≤ T.toNat ∨ T.toNat + 253 ≤ q.toNat := by omega
theorem mx_ge {q : UInt64} {a k l : Nat} (hq : q.toNat = a + k) (h : l ≤ a) : l ≤ q.toNat := by omega
theorem mx_16 {q : UInt64} {a k : Nat} (hq : q.toNat = a + k) (h : a + 500 < 2 ^ 64) (hk : k ≤ 400) :
    q.toNat + 16 ≤ 2 ^ 64 := by omega
theorem mx_out {q : UInt64} {a b : Nat} (hq : q.toNat = a + 88) (h : b + 500 ≤ a ∨ a + 500 ≤ b) :
    q.toNat + 8 ≤ b + 88 ∨ b + 216 ≤ q.toNat := by omega
theorem kx_mk {X q : UInt64} {a j n : Nat} (hX : X.toNat = a + j) (hq : q.toNat = a + n)
    (hn : 144 ≤ n ∧ n ≤ 200) (hj : j + 8 ≤ 144 ∨ 208 ≤ j) : Apart X q := by unfold Apart; omega
theorem kx_out {q : UInt64} {a b n : Nat} (hq : q.toNat = a + n) (hn : 144 ≤ n ∧ n ≤ 200)
    (h : b + 500 ≤ a ∨ a + 500 ≤ b) : q.toNat + 8 ≤ b + 88 ∨ b + 216 ≤ q.toNat := by omega

set_option maxHeartbeats 8000000 in
/-- LQ-M. Liquidate leaves both positions it touches with their magic set: the liquidated
    position (checked, not opened) and the liquidator's position (opened if new). -/
theorem liq_magic_exit {market pos liqPos liqDTok dVault owner : AccountView} {progId : Ptr} {now : UInt64}
    {da ca : UInt8} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO1 : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hO2 : openOrCheckPosition liqPos market owner progId true u3 = .ok () u4)
    (hda : da = 0 ∨ da = 1) (hca : ca = 0 ∨ ca = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hLM : liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat)
    (hLP : liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat)
    (hPL : ACC_MEM_LO.toNat ≤ pos.toNat) (hLL : ACC_MEM_LO.toNat ≤ liqPos.toNat)
    (h2 : liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat)
    (h3 : liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat)
    (h5 : dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat)
    (h6 : dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat)
    (hsp : 400 ≤ s.stackSp.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) (hspL : s.stackSp.toNat ≤ liqPos.toNat)
    (hu4 : u4.stackSp.toNat ≤ s.stackSp.toNat)
    (tfr : ∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        (q.toNat + 8 ≤ liqDTok.toNat ∨ liqDTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ dVault.toNat ∨ dVault.toNat + 253 ≤ q.toNat) →
        Apart (pos + (ABI.accDataOffset + posDebtOff da)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_CASH))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (liqPos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
        s'.readU64 q = t.readU64 q)
    (midq : ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      t.readU64 q = u4.readU64 q)
    (back : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      t.readU64 q = s.readU64 q) :
    s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC ∧
      s'.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have pm := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have lm := addr_eq liqPos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    constructor
    · rw [tfr _ (mx_ge pm hPL) (mx_16 pm hP (by decide)) (mx_tok pm h2 (by decide)) (mx_tok pm h5 (by decide)) (mx_same xD0 pm (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xC0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xQ pm (by decide)) (mx_far xL pm hLP (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD0 pm (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD1 pm (by decide)),
        back _ (mx_ge pm hspP) (mx_16 pm hP (by decide)) (mx_same xD0 pm (by decide)) (mx_same xN0 pm (by decide)) (mx_same xD1 pm (by decide)) (mx_same xN1 pm (by decide)) (mx_far xLD pm hLP (by decide) (by decide)) (mx_far xLN pm hLP (by decide) (by decide)) (mx_far xI0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xI1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xT pm (Or.symm hPM) (by decide) (by decide)) (mx_out pm hLP)]
      exact front_magic_false hN hA hO1 hM hP hPM (by omega) hspP
    · rw [tfr _ (mx_ge lm hLL) (mx_16 lm hL (by decide)) (mx_tok lm h3 (by decide)) (mx_tok lm h6 (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xC0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xQ lm (Or.symm hLP) (by decide) (by decide)) (mx_same xL lm (by decide)) (mx_far xR0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xR1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)),
        midq _ (mx_ge lm (Nat.le_trans hu4 hspL)) (mx_16 lm hL (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN1 lm (Or.symm hLP) (by decide) (by decide)) (mx_same xLD lm (by decide)) (mx_same xLN lm (by decide))]
      exact openOrCheck_magic hL hO2
  · have pm := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have lm := addr_eq liqPos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    constructor
    · rw [tfr _ (mx_ge pm hPL) (mx_16 pm hP (by decide)) (mx_tok pm h2 (by decide)) (mx_tok pm h5 (by decide)) (mx_same xD0 pm (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xC0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xQ pm (by decide)) (mx_far xL pm hLP (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD0 pm (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD1 pm (by decide)),
        back _ (mx_ge pm hspP) (mx_16 pm hP (by decide)) (mx_same xD0 pm (by decide)) (mx_same xN0 pm (by decide)) (mx_same xD1 pm (by decide)) (mx_same xN1 pm (by decide)) (mx_far xLD pm hLP (by decide) (by decide)) (mx_far xLN pm hLP (by decide) (by decide)) (mx_far xI0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xI1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xT pm (Or.symm hPM) (by decide) (by decide)) (mx_out pm hLP)]
      exact front_magic_false hN hA hO1 hM hP hPM (by omega) hspP
    · rw [tfr _ (mx_ge lm hLL) (mx_16 lm hL (by decide)) (mx_tok lm h3 (by decide)) (mx_tok lm h6 (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xC0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xQ lm (Or.symm hLP) (by decide) (by decide)) (mx_same xL lm (by decide)) (mx_far xR0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xR1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)),
        midq _ (mx_ge lm (Nat.le_trans hu4 hspL)) (mx_16 lm hL (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN1 lm (Or.symm hLP) (by decide) (by decide)) (mx_same xLD lm (by decide)) (mx_same xLN lm (by decide))]
      exact openOrCheck_magic hL hO2
  · have pm := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have lm := addr_eq liqPos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    constructor
    · rw [tfr _ (mx_ge pm hPL) (mx_16 pm hP (by decide)) (mx_tok pm h2 (by decide)) (mx_tok pm h5 (by decide)) (mx_same xD1 pm (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xC1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xQ pm (by decide)) (mx_far xL pm hLP (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD0 pm (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD1 pm (by decide)),
        back _ (mx_ge pm hspP) (mx_16 pm hP (by decide)) (mx_same xD0 pm (by decide)) (mx_same xN0 pm (by decide)) (mx_same xD1 pm (by decide)) (mx_same xN1 pm (by decide)) (mx_far xLD pm hLP (by decide) (by decide)) (mx_far xLN pm hLP (by decide) (by decide)) (mx_far xI0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xI1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xT pm (Or.symm hPM) (by decide) (by decide)) (mx_out pm hLP)]
      exact front_magic_false hN hA hO1 hM hP hPM (by omega) hspP
    · rw [tfr _ (mx_ge lm hLL) (mx_16 lm hL (by decide)) (mx_tok lm h3 (by decide)) (mx_tok lm h6 (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xC1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xQ lm (Or.symm hLP) (by decide) (by decide)) (mx_same xL lm (by decide)) (mx_far xR0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xR1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)),
        midq _ (mx_ge lm (Nat.le_trans hu4 hspL)) (mx_16 lm hL (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN1 lm (Or.symm hLP) (by decide) (by decide)) (mx_same xLD lm (by decide)) (mx_same xLN lm (by decide))]
      exact openOrCheck_magic hL hO2
  · have pm := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have lm := addr_eq liqPos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
    have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    constructor
    · rw [tfr _ (mx_ge pm hPL) (mx_16 pm hP (by decide)) (mx_tok pm h2 (by decide)) (mx_tok pm h5 (by decide)) (mx_same xD1 pm (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xC1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xQ pm (by decide)) (mx_far xL pm hLP (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD0 pm (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_same xD1 pm (by decide)),
        back _ (mx_ge pm hspP) (mx_16 pm hP (by decide)) (mx_same xD0 pm (by decide)) (mx_same xN0 pm (by decide)) (mx_same xD1 pm (by decide)) (mx_same xN1 pm (by decide)) (mx_far xLD pm hLP (by decide) (by decide)) (mx_far xLN pm hLP (by decide) (by decide)) (mx_far xI0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR0 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xI1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xB1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xR1 pm (Or.symm hPM) (by decide) (by decide)) (mx_far xT pm (Or.symm hPM) (by decide) (by decide)) (mx_out pm hLP)]
      exact front_magic_false hN hA hO1 hM hP hPM (by omega) hspP
    · rw [tfr _ (mx_ge lm hLL) (mx_16 lm hL (by decide)) (mx_tok lm h3 (by decide)) (mx_tok lm h6 (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xC1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xQ lm (Or.symm hLP) (by decide) (by decide)) (mx_same xL lm (by decide)) (mx_far xR0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB0 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xR1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xB1 lm (Or.symm hLM) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)),
        midq _ (mx_ge lm (Nat.le_trans hu4 hspL)) (mx_16 lm hL (by decide)) (mx_far xD0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN0 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xD1 lm (Or.symm hLP) (by decide) (by decide)) (mx_far xN1 lm (Or.symm hLP) (by decide) (by decide)) (mx_same xLD lm (by decide)) (mx_same xLN lm (by decide))]
      exact openOrCheck_magic hL hO2

set_option maxHeartbeats 8000000 in
/-- Liquidate leaves the market's two stored vault keys unchanged. -/
theorem liq_keys {market pos liqPos liqDTok dVault owner : AccountView} {progId : Ptr} {now : UInt64}
    {da ca : UInt8} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO1 : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hO2 : openOrCheckPosition liqPos market owner progId true u3 = .ok () u4)
    (hda : da = 0 ∨ da = 1) (hca : ca = 0 ∨ ca = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hLM : liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat)
    (hLP : liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat)
    (hPL : ACC_MEM_LO.toNat ≤ pos.toNat) (hLL : ACC_MEM_LO.toNat ≤ liqPos.toNat)
    (h2 : liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat)
    (h3 : liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat)
    (h5 : dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat)
    (h6 : dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat)
    (hsp : 400 ≤ s.stackSp.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) (hspL : s.stackSp.toNat ≤ liqPos.toNat)
    (hu4 : u4.stackSp.toNat ≤ s.stackSp.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h1 : liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat)
    (h4 : dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat)
    (tfr : ∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        (q.toNat + 8 ≤ liqDTok.toNat ∨ liqDTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ dVault.toNat ∨ dVault.toNat + 253 ≤ q.toNat) →
        Apart (pos + (ABI.accDataOffset + posDebtOff da)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_CASH))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (liqPos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
        s'.readU64 q = t.readU64 q)
    (midq : ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      t.readU64 q = u4.readU64 q)
    (back : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      t.readU64 q = s.readU64 q) :
    KeysSame s s' market := by
  refine keysSame_of hM (fun q n hn hq => ?_)
  have n4 : n ≤ 400 := Nat.le_trans hn.2 (by decide)
  have n2 : n ≤ 200 := hn.2
  have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
  have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
  have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have xBd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xCd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xDd := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xDd hq hPM (by decide) n4) (kx_mk xBd hq hn (by decide)) (kx_mk xCd hq hn (by decide)) (mx_far xQ hq hPM (by decide) n4) (mx_far xL hq hLM (by decide) n4) (kx_mk xR0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (kx_mk xR1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
    exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far xLD hq hLM (by decide) n4) (mx_far xLN hq hLM (by decide) n4) (kx_mk xI0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (kx_mk xR0 hq hn (by decide)) (kx_mk xI1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (kx_mk xR1 hq hn (by decide)) (kx_mk xT hq hn (by decide)) (kx_out hq hn hLM)
  · have xBd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have xCd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have xDd := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xDd hq hPM (by decide) n4) (kx_mk xBd hq hn (by decide)) (kx_mk xCd hq hn (by decide)) (mx_far xQ hq hPM (by decide) n4) (mx_far xL hq hLM (by decide) n4) (kx_mk xR0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (kx_mk xR1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
    exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far xLD hq hLM (by decide) n4) (mx_far xLN hq hLM (by decide) n4) (kx_mk xI0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (kx_mk xR0 hq hn (by decide)) (kx_mk xI1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (kx_mk xR1 hq hn (by decide)) (kx_mk xT hq hn (by decide)) (kx_out hq hn hLM)
  · have xBd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xCd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xDd := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xDd hq hPM (by decide) n4) (kx_mk xBd hq hn (by decide)) (kx_mk xCd hq hn (by decide)) (mx_far xQ hq hPM (by decide) n4) (mx_far xL hq hLM (by decide) n4) (kx_mk xR0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (kx_mk xR1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
    exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far xLD hq hLM (by decide) n4) (mx_far xLN hq hLM (by decide) n4) (kx_mk xI0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (kx_mk xR0 hq hn (by decide)) (kx_mk xI1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (kx_mk xR1 hq hn (by decide)) (kx_mk xT hq hn (by decide)) (kx_out hq hn hLM)
  · have xBd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have xCd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have xDd := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have xLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have xLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xDd hq hPM (by decide) n4) (kx_mk xBd hq hn (by decide)) (kx_mk xCd hq hn (by decide)) (mx_far xQ hq hPM (by decide) n4) (mx_far xL hq hLM (by decide) n4) (kx_mk xR0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (kx_mk xR1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
    exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far xLD hq hLM (by decide) n4) (mx_far xLN hq hLM (by decide) n4) (kx_mk xI0 hq hn (by decide)) (kx_mk xB0 hq hn (by decide)) (kx_mk xR0 hq hn (by decide)) (kx_mk xI1 hq hn (by decide)) (kx_mk xB1 hq hn (by decide)) (kx_mk xR1 hq hn (by decide)) (kx_mk xT hq hn (by decide)) (kx_out hq hn hLM)



set_option maxHeartbeats 16000000 in
/-- L6 (ledger step "move", entry to exit). Every successful Liquidate, from the entry state s
    to the final state s': some shares (<= what the liquidated position held at entry) come
    off that position's collateral shares; the reserve's total shares are unchanged; the other
    asset's total and the position's other-asset shares are unchanged; and either the
    liquidator's position (already open) gains exactly those shares with its other-asset
    shares unchanged, or it was opened by this Liquidate and now holds exactly those shares,
    with 0 in the other asset. Hypotheses: as L5, with stack facts at entry instead (400+
    bytes of stack, stack below the market and both positions). -/
theorem handleLiquidate_shares_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧ (
      (da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
      (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat → ACC_MEM_LO.toNat ≤ liqPos.toNat →
      (liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat) →
      (dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat) →
      TransferInPre s2 tokenProg liqDTok dMint dVault liq →
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat →
      ((∃ shares : UInt64,
        shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat - shares.toNat ∧
        fld s' market ca R_SHARES = fld s market ca R_SHARES ∧
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
          s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
            s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
        (((s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
            (s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
            s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) =
              s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b))) ∨
         (s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
          (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat = shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
            s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) = 0))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC ∧
      s'.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC) ∧ KeysSame s s' market) := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, held, sw,
    t, s1, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, owner, pS, pU, pp,
    hPin, hN, hA, hO1, hO2, hOw, hR0, hR1, hR2, hLq, hX⟩ := handleLiquidate_share_step_pre h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, hPin, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP hspL
  have FR := liq_front hN hA hO1 hO2 hM hL (by omega) hLM hspL
  obtain ⟨bD0, -⟩ := addr_small _ _ hP (offD _ (Or.inl rfl))
  obtain ⟨bD1, -⟩ := addr_small _ _ hP (offD _ (Or.inr rfl))
  have oN0 : (ABI.accDataOffset + posSnapOff (0:UInt8)).toNat ≤ 400 := by decide
  have oN1 : (ABI.accDataOffset + posSnapOff (1:UInt8)).toNat ≤ 400 := by decide
  have oNc : (ABI.accDataOffset + posSnapOff ca).toNat ≤ 400 := by rcases hca with rfl | rfl <;> decide
  obtain ⟨bN0, -⟩ := addr_small _ _ hP oN0
  obtain ⟨bN1, -⟩ := addr_small _ _ hP oN1
  obtain ⟨bDc, -⟩ := addr_small _ _ hL (offD _ hca)
  obtain ⟨bNc, -⟩ := addr_small _ _ hL oNc
  have MID := liq_mid hOw hR0 hR1 hR2 hLq (by have := FR.1; omega)
    (by rw [bD0]; have := offD _ (Or.inl (rfl : (0:UInt8) = 0)); omega)
    (by rw [bN0]; omega)
    (by rw [bD1]; have := offD _ (Or.inr (rfl : (1:UInt8) = 1)); omega)
    (by rw [bN1]; omega)
    (by rw [bDc]; have := offD _ hca; omega)
    (by rw [bNc]; omega)
  clear bD0 bD1 bN0 bN1 bDc bNc
  obtain ⟨rdT, tfr, hle, hQ, hLq, hS⟩ := hX hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
    (by have := MID.1; have := FR.1; omega) (by have := MID.2.1; have := FR.2.1; omega)
    (by have := MID.2.1; have := FR.2.1; omega)
  generalize (if sw ≤ held then sw else held) = shares at hle hQ hLq
  have midq : ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      t.readU64 q = u4.readU64 q := by
    intro q hq hq16 a1 a2 a3 a4 a5 a6
    rw [rdT q (Nat.le_trans MID.2.1 hq) hq16]
    exact MID.2.2 q hq hq16 a1 a2 a3 a4 a5 a6
  have back : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      t.readU64 q = s.readU64 q := by
    intro q hq hq16 a1 a2 a3 a4 a5 a6 x1 x2 x3 x4 x5 x6 x7 hfar
    rw [midq q (Nat.le_trans FR.2.1 hq) hq16 a1 a2 a3 a4 a5 a6]
    exact FR.2.2.1 q hq hq16 x1 x2 x3 x4 x5 x6 x7 hfar
  have backL : (∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      u4.readU64 q = s.readU64 q) → ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      t.readU64 q = s.readU64 q := by
    intro hfl q hq hq16 a1 a2 a3 a4 a5 a6 x1 x2 x3 x4 x5 x6 x7
    rw [midq q (Nat.le_trans FR.2.1 hq) hq16 a1 a2 a3 a4 a5 a6]
    exact hfl q hq hq16 x1 x2 x3 x4 x5 x6 x7
  refine ⟨⟨?_, liq_magic_exit hN hA hO1 hO2 hda hca hM hP hL hPM hLM hLP hPL hLL h2 h3 h5 h6 hsp hspP hspL FR.2.1 tfr midq back⟩, liq_keys hN hA hO1 hO2 hda hca hM hP hL hPM hLM hLP hPL hLL h2 h3 h5 h6 hsp hspP hspL FR.2.1 hML hspM h1 h4 tfr midq back⟩
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  ·
    have eS0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have eS1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have eI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have eB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have eI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    have eB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have eT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have eCd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have eBd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have eDd := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eL0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eL1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have tS : t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := back _ (qgeA eS0 hspM) (q16A eS0 hM (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apX eN0 eS0 hPM (by decide) (by decide)) (apX eD1 eS0 hPM (by decide) (by decide)) (apX eN1 eS0 hPM (by decide) (by decide)) (apX eLD eS0 hLM (by decide) (by decide)) (apX eLN eS0 hLM (by decide) (by decide)) (apS eI0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apS eR0 eS0 (by decide)) (apS eI1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apS eR1 eS0 (by decide)) (apS eT eS0 (by decide)) (farA eS0 hLM (by decide))
    have tQ : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := back _ (qgeA eQ0 hspP) (q16A eQ0 hP (by decide)) (apS eD0 eQ0 (by decide)) (apS eN0 eQ0 (by decide)) (apS eD1 eQ0 (by decide)) (apS eN1 eQ0 (by decide)) (apX eLD eQ0 hLP (by decide) (by decide)) (apX eLN eQ0 hLP (by decide) (by decide)) (apX eI0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ0 (Or.symm hPM) (by decide) (by decide)) (farA eQ0 hLP (by decide))
    have tSb : t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := back _ (qgeA eS1 hspM) (q16A eS1 hM (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apX eN0 eS1 hPM (by decide) (by decide)) (apX eD1 eS1 hPM (by decide) (by decide)) (apX eN1 eS1 hPM (by decide) (by decide)) (apX eLD eS1 hLM (by decide) (by decide)) (apX eLN eS1 hLM (by decide) (by decide)) (apS eI0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apS eR0 eS1 (by decide)) (apS eI1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apS eR1 eS1 (by decide)) (apS eT eS1 (by decide)) (farA eS1 hLM (by decide))
    have tQb : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := back _ (qgeA eQ1 hspP) (q16A eQ1 hP (by decide)) (apS eD0 eQ1 (by decide)) (apS eN0 eQ1 (by decide)) (apS eD1 eQ1 (by decide)) (apS eN1 eQ1 (by decide)) (apX eLD eQ1 hLP (by decide) (by decide)) (apX eLN eQ1 hLP (by decide) (by decide)) (apX eI0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ1 (Or.symm hPM) (by decide) (by decide)) (farA eQ1 hLP (by decide))
    have fSb : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := tfr _ (qgeA eS1 hML) (q16A eS1 hM (by decide)) (tokA eS1 h1 (by decide)) (tokA eS1 h4 (by decide)) (apX eDd eS1 hPM (by decide) (by decide)) (apS eBd eS1 (by decide)) (apS eCd eS1 (by decide)) (apX eQ0 eS1 hPM (by decide) (by decide)) (apX eL0 eS1 hLM (by decide) (by decide)) (apS eR0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apS eR1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apX eD1 eS1 hPM (by decide) (by decide))
    have fQb : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := tfr _ (qgeA eQ1 hPL) (q16A eQ1 hP (by decide)) (tokA eQ1 h2 (by decide)) (tokA eQ1 h5 (by decide)) (apS eDd eQ1 (by decide)) (apX eBd eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eCd eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eQ0 eQ1 (by decide)) (apX eL0 eQ1 hLP (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eD0 eQ1 (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eD1 eQ1 (by decide))
    have fLb : s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := tfr _ (qgeA eL1 hLL) (q16A eL1 hL (by decide)) (tokA eL1 h3 (by decide)) (tokA eL1 h6 (by decide)) (apX eDd eL1 (Or.symm hLP) (by decide) (by decide)) (apX eBd eL1 (Or.symm hLM) (by decide) (by decide)) (apX eCd eL1 (Or.symm hLM) (by decide) (by decide)) (apX eQ0 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eL0 eL1 (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide))
    refine ⟨shares, by rw [← tQ]; exact hle, by rw [hQ, tQ], by unfold fld at hS ⊢; rw [hS, tS], ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨by rw [fSb, tSb], by rw [fQb, tQb]⟩
    · rcases FR.2.2.2 with hfl | ⟨mz, z0, z1⟩
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := backL hfl _ (qgeA eL0 hspL) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide)) (apX eI0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eT eL0 (Or.symm hLM) (by decide) (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := backL hfl _ (qgeA eL1 hspL) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide)) (apX eI0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eT eL1 (Or.symm hLM) (by decide) (by decide))
        left
        refine ⟨by rw [hLq, tL], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [fLb, tLb]
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := midq _ (qgeA eL0 (Nat.le_trans FR.2.1 hspL)) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := midq _ (qgeA eL1 (Nat.le_trans FR.2.1 hspL)) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide))
        right
        refine ⟨mz, by rw [hLq, tL, z0]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [fLb, tLb, z1]
  ·
    have eS0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have eS1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have eI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have eB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have eI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    have eB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have eT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have eCd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have eBd := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have eDd := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eL0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eL1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have tS : t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := back _ (qgeA eS1 hspM) (q16A eS1 hM (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apX eN0 eS1 hPM (by decide) (by decide)) (apX eD1 eS1 hPM (by decide) (by decide)) (apX eN1 eS1 hPM (by decide) (by decide)) (apX eLD eS1 hLM (by decide) (by decide)) (apX eLN eS1 hLM (by decide) (by decide)) (apS eI0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apS eR0 eS1 (by decide)) (apS eI1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apS eR1 eS1 (by decide)) (apS eT eS1 (by decide)) (farA eS1 hLM (by decide))
    have tQ : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := back _ (qgeA eQ1 hspP) (q16A eQ1 hP (by decide)) (apS eD0 eQ1 (by decide)) (apS eN0 eQ1 (by decide)) (apS eD1 eQ1 (by decide)) (apS eN1 eQ1 (by decide)) (apX eLD eQ1 hLP (by decide) (by decide)) (apX eLN eQ1 hLP (by decide) (by decide)) (apX eI0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ1 (Or.symm hPM) (by decide) (by decide)) (farA eQ1 hLP (by decide))
    have tSb : t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := back _ (qgeA eS0 hspM) (q16A eS0 hM (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apX eN0 eS0 hPM (by decide) (by decide)) (apX eD1 eS0 hPM (by decide) (by decide)) (apX eN1 eS0 hPM (by decide) (by decide)) (apX eLD eS0 hLM (by decide) (by decide)) (apX eLN eS0 hLM (by decide) (by decide)) (apS eI0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apS eR0 eS0 (by decide)) (apS eI1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apS eR1 eS0 (by decide)) (apS eT eS0 (by decide)) (farA eS0 hLM (by decide))
    have tQb : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := back _ (qgeA eQ0 hspP) (q16A eQ0 hP (by decide)) (apS eD0 eQ0 (by decide)) (apS eN0 eQ0 (by decide)) (apS eD1 eQ0 (by decide)) (apS eN1 eQ0 (by decide)) (apX eLD eQ0 hLP (by decide) (by decide)) (apX eLN eQ0 hLP (by decide) (by decide)) (apX eI0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ0 (Or.symm hPM) (by decide) (by decide)) (farA eQ0 hLP (by decide))
    have fSb : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := tfr _ (qgeA eS0 hML) (q16A eS0 hM (by decide)) (tokA eS0 h1 (by decide)) (tokA eS0 h4 (by decide)) (apX eDd eS0 hPM (by decide) (by decide)) (apS eBd eS0 (by decide)) (apS eCd eS0 (by decide)) (apX eQ1 eS0 hPM (by decide) (by decide)) (apX eL1 eS0 hLM (by decide) (by decide)) (apS eR0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apS eR1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apX eD1 eS0 hPM (by decide) (by decide))
    have fQb : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := tfr _ (qgeA eQ0 hPL) (q16A eQ0 hP (by decide)) (tokA eQ0 h2 (by decide)) (tokA eQ0 h5 (by decide)) (apS eDd eQ0 (by decide)) (apX eBd eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eCd eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eQ1 eQ0 (by decide)) (apX eL1 eQ0 hLP (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eD0 eQ0 (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eD1 eQ0 (by decide))
    have fLb : s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := tfr _ (qgeA eL0 hLL) (q16A eL0 hL (by decide)) (tokA eL0 h3 (by decide)) (tokA eL0 h6 (by decide)) (apX eDd eL0 (Or.symm hLP) (by decide) (by decide)) (apX eBd eL0 (Or.symm hLM) (by decide) (by decide)) (apX eCd eL0 (Or.symm hLM) (by decide) (by decide)) (apX eQ1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eL1 eL0 (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide))
    refine ⟨shares, by rw [← tQ]; exact hle, by rw [hQ, tQ], by unfold fld at hS ⊢; rw [hS, tS], ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · exact ⟨by rw [fSb, tSb], by rw [fQb, tQb]⟩
      · exact absurd rfl hne
    · rcases FR.2.2.2 with hfl | ⟨mz, z0, z1⟩
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := backL hfl _ (qgeA eL1 hspL) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide)) (apX eI0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eT eL1 (Or.symm hLM) (by decide) (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := backL hfl _ (qgeA eL0 hspL) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide)) (apX eI0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eT eL0 (Or.symm hLM) (by decide) (by decide))
        left
        refine ⟨by rw [hLq, tL], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [fLb, tLb]
        · exact absurd rfl hne
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := midq _ (qgeA eL1 (Nat.le_trans FR.2.1 hspL)) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := midq _ (qgeA eL0 (Nat.le_trans FR.2.1 hspL)) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide))
        right
        refine ⟨mz, by rw [hLq, tL, z1]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [fLb, tLb, z0]
        · exact absurd rfl hne
  ·
    have eS0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have eS1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have eI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have eB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have eI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    have eB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have eT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have eCd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have eBd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have eDd := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eL0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eL1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have tS : t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := back _ (qgeA eS0 hspM) (q16A eS0 hM (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apX eN0 eS0 hPM (by decide) (by decide)) (apX eD1 eS0 hPM (by decide) (by decide)) (apX eN1 eS0 hPM (by decide) (by decide)) (apX eLD eS0 hLM (by decide) (by decide)) (apX eLN eS0 hLM (by decide) (by decide)) (apS eI0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apS eR0 eS0 (by decide)) (apS eI1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apS eR1 eS0 (by decide)) (apS eT eS0 (by decide)) (farA eS0 hLM (by decide))
    have tQ : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := back _ (qgeA eQ0 hspP) (q16A eQ0 hP (by decide)) (apS eD0 eQ0 (by decide)) (apS eN0 eQ0 (by decide)) (apS eD1 eQ0 (by decide)) (apS eN1 eQ0 (by decide)) (apX eLD eQ0 hLP (by decide) (by decide)) (apX eLN eQ0 hLP (by decide) (by decide)) (apX eI0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ0 (Or.symm hPM) (by decide) (by decide)) (farA eQ0 hLP (by decide))
    have tSb : t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := back _ (qgeA eS1 hspM) (q16A eS1 hM (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apX eN0 eS1 hPM (by decide) (by decide)) (apX eD1 eS1 hPM (by decide) (by decide)) (apX eN1 eS1 hPM (by decide) (by decide)) (apX eLD eS1 hLM (by decide) (by decide)) (apX eLN eS1 hLM (by decide) (by decide)) (apS eI0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apS eR0 eS1 (by decide)) (apS eI1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apS eR1 eS1 (by decide)) (apS eT eS1 (by decide)) (farA eS1 hLM (by decide))
    have tQb : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := back _ (qgeA eQ1 hspP) (q16A eQ1 hP (by decide)) (apS eD0 eQ1 (by decide)) (apS eN0 eQ1 (by decide)) (apS eD1 eQ1 (by decide)) (apS eN1 eQ1 (by decide)) (apX eLD eQ1 hLP (by decide) (by decide)) (apX eLN eQ1 hLP (by decide) (by decide)) (apX eI0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ1 (Or.symm hPM) (by decide) (by decide)) (farA eQ1 hLP (by decide))
    have fSb : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := tfr _ (qgeA eS1 hML) (q16A eS1 hM (by decide)) (tokA eS1 h1 (by decide)) (tokA eS1 h4 (by decide)) (apX eDd eS1 hPM (by decide) (by decide)) (apS eBd eS1 (by decide)) (apS eCd eS1 (by decide)) (apX eQ0 eS1 hPM (by decide) (by decide)) (apX eL0 eS1 hLM (by decide) (by decide)) (apS eR0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apS eR1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apX eD1 eS1 hPM (by decide) (by decide))
    have fQb : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := tfr _ (qgeA eQ1 hPL) (q16A eQ1 hP (by decide)) (tokA eQ1 h2 (by decide)) (tokA eQ1 h5 (by decide)) (apS eDd eQ1 (by decide)) (apX eBd eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eCd eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eQ0 eQ1 (by decide)) (apX eL0 eQ1 hLP (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eD0 eQ1 (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apS eD1 eQ1 (by decide))
    have fLb : s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := tfr _ (qgeA eL1 hLL) (q16A eL1 hL (by decide)) (tokA eL1 h3 (by decide)) (tokA eL1 h6 (by decide)) (apX eDd eL1 (Or.symm hLP) (by decide) (by decide)) (apX eBd eL1 (Or.symm hLM) (by decide) (by decide)) (apX eCd eL1 (Or.symm hLM) (by decide) (by decide)) (apX eQ0 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eL0 eL1 (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide))
    refine ⟨shares, by rw [← tQ]; exact hle, by rw [hQ, tQ], by unfold fld at hS ⊢; rw [hS, tS], ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨by rw [fSb, tSb], by rw [fQb, tQb]⟩
    · rcases FR.2.2.2 with hfl | ⟨mz, z0, z1⟩
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := backL hfl _ (qgeA eL0 hspL) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide)) (apX eI0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eT eL0 (Or.symm hLM) (by decide) (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := backL hfl _ (qgeA eL1 hspL) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide)) (apX eI0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eT eL1 (Or.symm hLM) (by decide) (by decide))
        left
        refine ⟨by rw [hLq, tL], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [fLb, tLb]
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := midq _ (qgeA eL0 (Nat.le_trans FR.2.1 hspL)) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := midq _ (qgeA eL1 (Nat.le_trans FR.2.1 hspL)) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide))
        right
        refine ⟨mz, by rw [hLq, tL, z0]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [fLb, tLb, z1]
  ·
    have eS0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have eS1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have eI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
    have eB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have eR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have eI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
    have eB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have eT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
    have eCd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have eBd := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have eQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have eN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have eD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have eDd := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eL0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have eL1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have eLD := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have eLN := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have tS : t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) := back _ (qgeA eS1 hspM) (q16A eS1 hM (by decide)) (apX eD0 eS1 hPM (by decide) (by decide)) (apX eN0 eS1 hPM (by decide) (by decide)) (apX eD1 eS1 hPM (by decide) (by decide)) (apX eN1 eS1 hPM (by decide) (by decide)) (apX eLD eS1 hLM (by decide) (by decide)) (apX eLN eS1 hLM (by decide) (by decide)) (apS eI0 eS1 (by decide)) (apS eB0 eS1 (by decide)) (apS eR0 eS1 (by decide)) (apS eI1 eS1 (by decide)) (apS eB1 eS1 (by decide)) (apS eR1 eS1 (by decide)) (apS eT eS1 (by decide)) (farA eS1 hLM (by decide))
    have tQ : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := back _ (qgeA eQ1 hspP) (q16A eQ1 hP (by decide)) (apS eD0 eQ1 (by decide)) (apS eN0 eQ1 (by decide)) (apS eD1 eQ1 (by decide)) (apS eN1 eQ1 (by decide)) (apX eLD eQ1 hLP (by decide) (by decide)) (apX eLN eQ1 hLP (by decide) (by decide)) (apX eI0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ1 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ1 (Or.symm hPM) (by decide) (by decide)) (farA eQ1 hLP (by decide))
    have tSb : t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := back _ (qgeA eS0 hspM) (q16A eS0 hM (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apX eN0 eS0 hPM (by decide) (by decide)) (apX eD1 eS0 hPM (by decide) (by decide)) (apX eN1 eS0 hPM (by decide) (by decide)) (apX eLD eS0 hLM (by decide) (by decide)) (apX eLN eS0 hLM (by decide) (by decide)) (apS eI0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apS eR0 eS0 (by decide)) (apS eI1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apS eR1 eS0 (by decide)) (apS eT eS0 (by decide)) (farA eS0 hLM (by decide))
    have tQb : t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := back _ (qgeA eQ0 hspP) (q16A eQ0 hP (by decide)) (apS eD0 eQ0 (by decide)) (apS eN0 eQ0 (by decide)) (apS eD1 eQ0 (by decide)) (apS eN1 eQ0 (by decide)) (apX eLD eQ0 hLP (by decide) (by decide)) (apX eLN eQ0 hLP (by decide) (by decide)) (apX eI0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eI1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eT eQ0 (Or.symm hPM) (by decide) (by decide)) (farA eQ0 hLP (by decide))
    have fSb : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) = t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) := tfr _ (qgeA eS0 hML) (q16A eS0 hM (by decide)) (tokA eS0 h1 (by decide)) (tokA eS0 h4 (by decide)) (apX eDd eS0 hPM (by decide) (by decide)) (apS eBd eS0 (by decide)) (apS eCd eS0 (by decide)) (apX eQ1 eS0 hPM (by decide) (by decide)) (apX eL1 eS0 hLM (by decide) (by decide)) (apS eR0 eS0 (by decide)) (apS eB0 eS0 (by decide)) (apX eD0 eS0 hPM (by decide) (by decide)) (apS eR1 eS0 (by decide)) (apS eB1 eS0 (by decide)) (apX eD1 eS0 hPM (by decide) (by decide))
    have fQb : s'.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = t.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := tfr _ (qgeA eQ0 hPL) (q16A eQ0 hP (by decide)) (tokA eQ0 h2 (by decide)) (tokA eQ0 h5 (by decide)) (apS eDd eQ0 (by decide)) (apX eBd eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eCd eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eQ1 eQ0 (by decide)) (apX eL1 eQ0 hLP (by decide) (by decide)) (apX eR0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB0 eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eD0 eQ0 (by decide)) (apX eR1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apX eB1 eQ0 (Or.symm hPM) (by decide) (by decide)) (apS eD1 eQ0 (by decide))
    have fLb : s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := tfr _ (qgeA eL0 hLL) (q16A eL0 hL (by decide)) (tokA eL0 h3 (by decide)) (tokA eL0 h6 (by decide)) (apX eDd eL0 (Or.symm hLP) (by decide) (by decide)) (apX eBd eL0 (Or.symm hLM) (by decide) (by decide)) (apX eCd eL0 (Or.symm hLM) (by decide) (by decide)) (apX eQ1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eL1 eL0 (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide))
    refine ⟨shares, by rw [← tQ]; exact hle, by rw [hQ, tQ], by unfold fld at hS ⊢; rw [hS, tS], ?_, ?_⟩
    · intro b hb hne
      rcases hb with rfl | rfl
      · exact ⟨by rw [fSb, tSb], by rw [fQb, tQb]⟩
      · exact absurd rfl hne
    · rcases FR.2.2.2 with hfl | ⟨mz, z0, z1⟩
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := backL hfl _ (qgeA eL1 hspL) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide)) (apX eI0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL1 (Or.symm hLM) (by decide) (by decide)) (apX eT eL1 (Or.symm hLM) (by decide) (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := backL hfl _ (qgeA eL0 hspL) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide)) (apX eI0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR0 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eI1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eB1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eR1 eL0 (Or.symm hLM) (by decide) (by decide)) (apX eT eL0 (Or.symm hLM) (by decide) (by decide))
        left
        refine ⟨by rw [hLq, tL], ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [fLb, tLb]
        · exact absurd rfl hne
      · have tL : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) := midq _ (qgeA eL1 (Nat.le_trans FR.2.1 hspL)) (q16A eL1 hL (by decide)) (apX eD0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL1 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL1 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL1 (by decide)) (apS eLN eL1 (by decide))
        have tLb : t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) = u4.readU64 (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) := midq _ (qgeA eL0 (Nat.le_trans FR.2.1 hspL)) (q16A eL0 hL (by decide)) (apX eD0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN0 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eD1 eL0 (Or.symm hLP) (by decide) (by decide)) (apX eN1 eL0 (Or.symm hLP) (by decide) (by decide)) (apS eLD eL0 (by decide)) (apS eLN eL0 (by decide))
        right
        refine ⟨mz, by rw [hLq, tL, z1]; simp, ?_⟩
        intro b hb hne
        rcases hb with rfl | rfl
        · rw [fLb, tLb, z0]
        · exact absurd rfl hne

theorem handleLiquidate_shares_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
      (da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
      market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
      (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat → ACC_MEM_LO.toNat ≤ liqPos.toNat →
      (liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat) →
      (liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat) →
      (dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat) →
      (dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat) →
      TransferInPre s2 tokenProg liqDTok dMint dVault liq →
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat →
      (∃ shares : UInt64,
        shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat - shares.toNat ∧
        fld s' market ca R_SHARES = fld s market ca R_SHARES ∧
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
          s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
            s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
        (((s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
            (s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
            s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) =
              s.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b))) ∨
         (s.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = 0 ∧
          (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat = shares.toNat ∧
          ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ ca →
            s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff b)) = 0))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC ∧
      s'.readU64 (liqPos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, -, H⟩ := handleLiquidate_shares_entry_pin h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 => (H x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21).1⟩

end Loanr.Proofs.ShareLiqEntry
