/-
  loanr proofs, part 32: Liquidate as one share-ledger step ("move") on the FINAL state.
  Same proof as L3 (LiquidateFinal) for the share fields, now with held tied to the stored
  position shares on t (from L4, LiquidateMath).
-/
import LoanrProofs.LiquidateFinal
import LoanrProofs.LiquidateMath

namespace Loanr.Proofs.ShareLiquidate
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.LiquidateFinal Loanr.Proofs.LiquidateMath

set_option maxHeartbeats 8000000 in
/-- L5 (source level, FINAL state, ledger step). Every successful Liquidate, from the state t
    where its writes start to the final state s': the position's stored collateral shares
    drop by exactly shares, with shares <= what it held on t; the liquidator's position gains
    exactly shares; the reserve's stored total shares are unchanged. This is the ledger step
    "move" of SharesSum (position and liquidator position are 500+ bytes apart, so distinct).
    Hypotheses: as L3, plus L4's stack assumptions at m0 (48 bytes of room, stack below the
    market and the position). -/
theorem handleLiquidate_share_step {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq debt held sw : UInt64) (t s1 s2 m0 : SvmState),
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
      48 ≤ m0.stackSp.toNat → m0.stackSp.toNat ≤ market.toNat → m0.stackSp.toNat ≤ pos.toNat →
      let shares := if sw ≤ held then sw else held
      shares.toNat ≤ (t.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat =
        (t.readU64 (pos + (ABI.accDataOffset + posSharesOff ca))).toNat - shares.toNat ∧
      (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
        (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
      fld s' market ca R_SHARES = fld t market ca R_SHARES := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, m0, n1, n2, hs, hW,
    ⟨tokenProg, liqDTok, dMint, dVault, liq, hT⟩, hX⟩ := handleLiquidate_math h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, held, sw,
    t, s1, s2, m0, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP shares
  obtain ⟨-, -, hheld, -⟩ := hX hda hca hM hP hsp hspM hspP
  clear hX
  have post := fun q hq hq16 hs hd hw => liq_post_read hM hP hW hPre hT q hq hq16 hs hd hw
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
    refine ⟨by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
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
    refine ⟨by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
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
    refine ⟨by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩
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
    refine ⟨by rw [← hheld]; exact hle', by rw [q1, ← hheld, UInt64.toNat_sub_of_le _ _ hle], q2, q3⟩

end Loanr.Proofs.ShareLiquidate

#print axioms Loanr.Proofs.ShareLiquidate.handleLiquidate_share_step
