/-
  loanr proofs, vault movement tied to instruction data: Liquidate.
  Copies of the linked/pin proofs with one more conjunct; the originals are unchanged.
-/
import LoanrProofs.VaultRun

namespace Loanr.Proofs.VMLiquidate
open Loanr.Proofs.Pin
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.VaultRun Loanr.Proofs.LiquidateMath

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Helper for VM: the linked front of Liquidate with the instruction-data value pinned. -/
theorem handleLiquidate_math_amt {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos : AccountView) (da ca : UInt8) (repayReq debt held sw : UInt64)
      (t s1 s2 m0 : SvmState) (now : UInt64) (u1 u2 u3 u4 u5 u6 u7 u8 : SvmState)
      (owner pS pU : AccountView) (pp : UInt64 × UInt64),
      repayReq = s.readU64 (ix + 3) ∧ unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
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
  refine ⟨_, _, _, _, _, _, _, _, _, t, _, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, _, _, _, _, rfl, hN, hA0, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, rfl, hW, ⟨_, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl, rfl⟩, cta_key (by assumption) (by assumption), h⟩, ?_⟩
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
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM5 (Liquidate, entry to exit, tied to the instruction data). As VE5, plus: the amount moved into the debt vault and added to its tracked cash is exactly the u64 repay amount in the instruction data (bytes 3..10). -/
theorem handleLiquidate_vault_move {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      repayReq = s.readU64 (ix + 3) ∧ (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      fld s' market da R_CASH = fld s market da R_CASH + repayReq.toNat ∧
      (splBalance s' dVault).toNat = (splBalance s dVault).toNat + repayReq.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      s.readU64 (liqPos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' liqDTok = splMint s' dVault) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, m0, now, u1, u2, u3, u4, u5,
    u6, u7, u8, owner, pS, pU, pp, hTie, hN, hA, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, hs, hW,
    ⟨tokenProg, liqDTok, dMint, dVault, liq, hPin, hK, hT⟩, hX⟩ := handleLiquidate_math_amt h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hTie, hPin, hK, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP hspL hspV
  have TL := liq_vault_tail ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
  have TW := liq_third_tail ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPre
  have OC := liq_other_cash ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPM hLM hML h1 h4 hPre
  have hUV := transfer_in_mint hPre hT
  have hPLen := front_pos_len hN hA (openOrCheck_len hO1) hM hP hPM (by omega) hspP
  have e3 := openOrCheck_false_state hO1
  subst e3
  have e5 := pure_state hOw
  subst e5
  have hQLen := front_pos_len hN hA (openOrCheck_len hO2) hM hL hLM (by omega) hspL
  have FR := liq_front_SF hN hA hO2 hR0 hR1 hR2 hLq hca hM hP hL hsp
  have m1 := FR.1
  have m2 := FR.2.1
  obtain ⟨rdT, -⟩ := hX hda hca hM hP (by omega) (by omega) (by omega)
  clear hX hN hA hO2 hR0 hR1 hR2 hLq n1 n2 hs hW hT
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      OutP liqPos q → t.readU64 q = s.readU64 q := fun q hq hq16 a1 a2 a3 => by
    rw [rdT q (by omega) hq16, FR.2.2 q hq hq16 ⟨a1, a2, a3⟩]
  have hVNW5 : dVault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVA := vault_addr dVault (by omega)
  have pV : (splBalance t dVault).toNat = (splBalance s dVault).toNat := by
    unfold splBalance
    rw [pre _ (by rw [hVA]; omega) (by rw [hVA]; omega) (by unfold SafeM; rw [hVA]; omega)
      (by unfold OutP; rw [hVA]; omega) (by unfold OutP; rw [hVA]; omega)]
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega)
    (by unfold OutP; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega)
    (by unfold OutP; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have fs : ∀ b : UInt8, (b = 0 ∨ b = 1) → fld t market b R_CASH = fld s market b R_CASH := by
    intro b hb; rcases hb with rfl | rfl
    · unfold fld; rw [p0]
    · unfold fld; rw [p1]
  have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
      s.stackSp.toNat ≤ W.toNat →
      (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
      (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
      splBalance s' W = splBalance s W := by
    intro W hWL hWN hWs hW0 hW1 hW2 hW3 hW4
    rw [TW W hWL hWN hW0 hW1 hW2 hW3 hW4]
    have hWA := vault_addr W (by omega)
    unfold splBalance
    rw [pre _ (by rw [hWA]; omega) (by rw [hWA]; omega) (by unfold SafeM; rw [hWA]; omega)
      (by unfold OutP; rw [hWA]; omega) (by unfold OutP; rw [hWA]; omega)]
  refine ⟨by rw [TL.1, fs da hda], by rw [TL.2.1, pV], fun b hb hne => ?_, hWF, hPLen, hQLen, hUV⟩
  rw [← fs b hb]; unfold fld; rw [OC b hb hne]

end Loanr.Proofs.VMLiquidate
