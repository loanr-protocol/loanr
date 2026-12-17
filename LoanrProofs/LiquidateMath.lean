/-
  loanr proofs, part 31: Liquidate's math before its writes, source level, and Liquidate as
  one share-ledger step. L4 keeps what the end-state proof (L1) threw away: the debt and the
  position's collateral shares that Liquidate writes back are the stored values on the state
  t where the writes start; the close factor (repay at most 50% of the debt, or all of it
  when 50% rounds to 0); and the seize formula (repaid value x (1 + bonus) / collateral
  price, converted to shares at the reserve's share price, rounded down at each step).
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Liquidate
import LoanrProofs.SolvencySource
import LoanrProofs.Accrue

namespace Loanr.Proofs.LiquidateMath
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.SolvencySource Loanr.Proofs.Accrue

/-- Field addresses for asset 0 or 1 sit at most 400 bytes into the account. -/
theorem addr_small (acc off : UInt64) (hacc : acc.toNat + 500 < 2 ^ 64)
    (hoff : off.toNat ≤ 400) : (acc + off).toNat = acc.toNat + off.toNat ∧ off.toNat ≤ 400 :=
  ⟨u64_add_toNat_noWrap (by omega), hoff⟩

theorem offQ (a : UInt8) (ha : a = 0 ∨ a = 1) : (ABI.accDataOffset + posSharesOff a).toNat ≤ 400 := by
  rcases ha with rfl | rfl <;> decide
theorem offD (a : UInt8) (ha : a = 0 ∨ a = 1) : (ABI.accDataOffset + posDebtOff a).toNat ≤ 400 := by
  rcases ha with rfl | rfl <;> decide
theorem offS (a : UInt8) (ha : a = 0 ∨ a = 1) : (ABI.accDataOffset + (reserveOff a + R_SHARES)).toNat ≤ 400 := by
  rcases ha with rfl | rfl <;> decide

set_option maxHeartbeats 8000000 in
/-- L4 (source level). Everything L1 says, plus, when the stack has 48 bytes of room and sits
    below the market and the position (stack below account memory), and both assets are 0 or 1:
    - debt = the position's stored debt in da on t (the state where the writes start);
    - close factor: repayReq <= debt x 5000 / 10000 (rounded down), or <= debt when that is 0;
    - held = the position's stored shares in ca on t, so shares = min(sharesWanted, held) <= held;
    - seize: repayUsd = floor(repayReq x debt price / unit(da)),
      seizeUsd = floor(repayUsd x (10000 + bonus(ca)) / 10000),
      seizeWanted = floor(seizeUsd x unit(ca) / collateral price),
      sharesWanted = floor(seizeWanted x totalShares / assets), where totalShares is the
      stored total shares of ca on t (> 0) and assets > 0. The prices are the pair the
      liquidation check accepted (p0 for SOL, p1 for USDC). -/
theorem handleLiquidate_math {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos : AccountView) (da ca : UInt8) (repayReq debt held sw : UInt64)
      (t s1 s2 m0 : SvmState),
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
        tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s') ∧
      ((da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
        48 ≤ m0.stackSp.toNat → m0.stackSp.toNat ≤ market.toNat → m0.stackSp.toNat ≤ pos.toNat →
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
  iterate 32 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h requireLiquidatable
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨p0, p1⟩, m0, -, h⟩ := hn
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
  refine ⟨_, _, _, _, _, _, _, _, _, t, _, s2, m0, n1, n2, rfl, hW, ⟨_, _, _, _, _, h⟩, ?_⟩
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
  refine ⟨?_, ?_, ?_, p0, p1, ru, su, swn, ts, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Loanr.Proofs.LiquidateMath

#print axioms Loanr.Proofs.LiquidateMath.handleLiquidate_math
