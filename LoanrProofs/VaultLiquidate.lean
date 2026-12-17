/-
  loanr proofs, part 27: Liquidate moves the debt vault's token balance and the debt reserve's tracked cash by the same amount.
-/
import LoanrProofs.LiquidateFinal
import LoanrProofs.VaultFrame

namespace Loanr.Proofs.VaultLiquidate
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.LiquidateFinal Loanr.Proofs.VaultFrame

set_option maxHeartbeats 8000000 in
/-- VL1. Every successful Liquidate, from the state t before its bookkeeping writes to the
    final state s', in both branches (position left empty or not): the debt reserve's
    tracked cash grows by exactly repayReq and the debt vault's SPL balance grows by
    exactly repayReq, so cash <= vault balance is kept and the surplus is unchanged.
    Write-off never touches cash or the vault. Same assumptions as LF1 (TransferInPre at
    the transfer state s2, accounts 500+ bytes apart). -/
theorem handleLiquidate_vault_cash {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (t s2 : SvmState),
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
      fld s' market da R_CASH = fld t market da R_CASH + repayReq.toNat ∧
      (splBalance s' dVault).toNat = (splBalance t dVault).toNat + repayReq.toNat ∧
      (fld t market da R_CASH ≤ (splBalance t dVault).toNat →
        fld s' market da R_CASH ≤ (splBalance s' dVault).toNat ∧
        (splBalance s' dVault).toNat - fld s' market da R_CASH =
          (splBalance t dVault).toNat - fld t market da R_CASH) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, n1, n2, hs, hW,
    tokenProg, liqDTok, dMint, dVault, liq, hT⟩ := handleLiquidate_end_state h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, t, s2, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
  have post := fun q hq hq16 hs hd hw => liq_post_read hM hP hW hPre hT q hq hq16 hs hd hw
  have hVNW : dVault.toNat + 160 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVb := (transfer_in_facts hPre hT).1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr dVault hVNW
  generalize AccountView.dataPtr dVault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have v2 : s2.readU64 Vp = s1.readU64 Vp := by
    rcases writeOffIfEmpty_cases hW with ⟨-, rfl⟩ | ⟨-, -, u, hw0, hw1⟩
    · rfl
    · rw [writeOffDebt_frame hw1 Vp (by omega) (by omega) (by omega) (by omega)
          (apX aW1R hVA h4.symm (by decide) (by decide)) (apX aW1B hVA h4.symm (by decide) (by decide))
          (apX aW1D hVA h5.symm (by decide) (by decide)),
        writeOffDebt_frame hw0 Vp (by omega) (by omega) (by omega) (by omega)
          (apX aW0R hVA h4.symm (by decide) (by decide)) (apX aW0B hVA h4.symm (by decide) (by decide))
          (apX aW0D hVA h5.symm (by decide) (by decide))]
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (0:UInt8) R_CASH = fld t market (0:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (0:UInt8) R_CASH = fld t market (0:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (1:UInt8) R_CASH = fld t market (1:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (1:UInt8) R_CASH = fld t market (1:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩

end Loanr.Proofs.VaultLiquidate

#print axioms Loanr.Proofs.VaultLiquidate.handleLiquidate_vault_cash
