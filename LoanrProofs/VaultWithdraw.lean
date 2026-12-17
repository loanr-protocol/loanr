/-
  loanr proofs, part 26: Withdraw moves the vault's token balance and the reserve's tracked
  cash by the same amount, source level plus lean-svm's SPL Token CPI spec.
-/
import LoanrProofs.WithdrawFinal
import LoanrProofs.VaultBorrow
import LoanrProofs.VaultFrame
import LoanrProofs.LiquidateFinal

namespace Loanr.Proofs.VaultWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Withdraw Loanr.Proofs.Accrue
open Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.VaultBorrow Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidateFinal

set_option maxHeartbeats 4000000 in
/-- VW1. Every successful Withdraw, from the state s1 where takeShares starts to the final
    state s': tracked cash drops by exactly amount (amount <= cash), the vault's SPL balance
    was >= amount and drops by exactly amount, so cash <= vault balance is kept and the
    surplus (vault - cash) is unchanged. Same token-program assumption as VB1
    (TransferOutPre at the transfer state s3). -/
theorem handleWithdraw_vault_cash {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 s3 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      8 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ market.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      fld s' market a R_CASH = fld s1 market a R_CASH - amount.toNat ∧
      amount.toNat ≤ fld s1 market a R_CASH ∧
      amount.toNat ≤ (splBalance s1 vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s1 vault).toNat - amount.toNat ∧
      (fld s1 market a R_CASH ≤ (splBalance s1 vault).toNat →
        fld s' market a R_CASH ≤ (splBalance s' vault).toNat ∧
        (splBalance s' vault).toNat - fld s' market a R_CASH =
          (splBalance s1 vault).toNat - fld s1 market a R_CASH) := by
  obtain ⟨market, pos, _, _, tokenProg, vault, mint, userTok, auth, a, req, _, amount, _, s1, s2, s3,
    hTS, hRW, hT⟩ := handleWithdraw_final h
  refine ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, s3, ?_⟩
  intro ha hM hP hdisj h8 hspM hspHi1 hML hPL hVM hUM hVP hUP hSp hSpHi hPre
  obtain ⟨progId, hCpi, hPol, hHand, hSpLo2, hSpHi2, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  have hTP : TransferPre s3 tokenProg vault userTok :=
    ⟨progId, hCpi, hPol, hHand, hTokLo, by omega, hTokId, ⟨hSrcLo, by omega⟩, ⟨hDstLo, by omega⟩⟩
  obtain ⟨-, -, -, -, hAmt, -, hVb, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
    hSpLo2 hSpHi2 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hSeedLo hSeedNW hDistinct hSlotsDisj hT
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  unfold splBalance at hAmt hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hAmt hVb hVA ⊢
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have G := requireWithinBorrowLimit_fr (by omega) hRW
  have v3 : s3.readU64 Vp = s2.readU64 Vp := G.2.2 Vp (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inl rfl) hM hP hdisj h8 hspM hTS
    have eC := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
    have v2 : s2.readU64 Vp = s1.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX hC hVA hVM.symm (by decide) (by decide))
    have hc : fld s' market (0:UInt8) R_CASH = fld s1 market (0:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC]
    rw [v3, v2] at hAmt hVb
    have hv : (s'.readU64 Vp).toNat = (s1.readU64 Vp).toNat - amount.toNat := by
      rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    refine ⟨hc, hAmtC, hAmt, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inr rfl) hM hP hdisj h8 hspM hTS
    have eC := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
    have v2 : s2.readU64 Vp = s1.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX hC hVA hVM.symm (by decide) (by decide))
    have hc : fld s' market (1:UInt8) R_CASH = fld s1 market (1:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC]
    rw [v3, v2] at hAmt hVb
    have hv : (s'.readU64 Vp).toNat = (s1.readU64 Vp).toNat - amount.toNat := by
      rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    refine ⟨hc, hAmtC, hAmt, hv, fun hle => ⟨by omega, by omega⟩⟩

end Loanr.Proofs.VaultWithdraw

#print axioms Loanr.Proofs.VaultWithdraw.handleWithdraw_vault_cash
