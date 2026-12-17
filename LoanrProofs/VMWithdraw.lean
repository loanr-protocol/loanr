/-
  loanr proofs, vault movement tied to instruction data: Withdraw.
  Copies of the linked/pin proofs with one more conjunct; the originals are unchanged.
-/
import LoanrProofs.VaultRun

namespace Loanr.Proofs.VMWithdraw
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
/-- Helper for VM: the linked front of Withdraw with the instruction-data value pinned. -/
theorem handleWithdraw_linked_amt {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (req now amount : UInt64)
      (bump : UInt8) (u1 u2 u5 u6 s2 s3 : SvmState),
      req = s.readU64 (ix + 2) ∧ (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      refreshDebt market pos 0 u2 = .ok () u5 ∧ refreshDebt market pos 1 u5 = .ok () u6 ∧
      takeShares market pos a req u6 = .ok amount s2 ∧
      requireWithinBorrowLimit market pos pS pU now s2 = .ok () s3 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s3 = .ok () s' := by
  unfold handleWithdraw at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u2, hA, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u3, hO, h⟩ := hn
  have hOL := openOrCheck_len hO
  have e3 := openOrCheck_false_state hO
  subst e3
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u4, hOw, h⟩ := hn
  have e4 := pure_state hOw
  subst e4
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u5, hR0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u6, hR1, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨amount, s1, hTS, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, s2, hRW, h⟩ := hn
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, cta_key (by assumption) (by assumption), hN, hA, hOL, hR0, hR1, hTS, hRW, h⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM4 (Withdraw, entry to exit, tied to the instruction data). As VE4, plus: the amount that leaves the vault is exactly what takeShares returns for the share count in the instruction data (bytes 2..9; u64 max = all shares), so takeShares_ok bounds it by the shares' pro-rata value and by reserve cash. -/
theorem handleWithdraw_vault_move {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      (∃ u6 : SvmState, takeShares market pos a (s.readU64 (ix + 2)) u6 = .ok amount s2) ∧ (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, _, _, tokenProg, vault, mint, userTok, auth, a, req, _, amount, _, u1, u2, u5, u6, s2, s3,
    hTie, hPin, hK, hN, hA, hOL, hR0, hR1, hTS, hRW, hT⟩ := handleWithdraw_linked_amt h
  refine ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, (by subst hTie; exact ⟨u6, hTS⟩), hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hUM hVP hUP hSp hSpHi hPre hsp hspM hspP hspV hspH
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have F0 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inl rfl) hP
    (by have := FN.1; have := FA.1; omega) (fun q hq => hq.2) hR0
  have F1 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inr rfl) hP
    (by have := FN.1; have := FA.1; have := F0.1; omega) (fun q hq => hq.2) hR1
  have FR := FN.trans (FA.trans (F0.trans F1))
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      u6.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => FR.2.2 q hq hq16 ⟨h1, h2⟩
  have h8 : 8 ≤ u6.stackSp.toNat := by have := FR.1; omega
  have hspM6 : u6.stackSp.toNat ≤ market.toNat := by have := FR.2.1; omega
  have hsp6 : u6.stackSp.toNat ≤ s.stackSp.toNat := FR.2.1
  obtain ⟨progId, hCpi, hPol, hHand, hSpLo2, hSpHi2, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  have hTP : TransferPre s3 tokenProg vault userTok :=
    ⟨progId, hCpi, hPol, hHand, hTokLo, by omega, hTokId, ⟨hSrcLo, by omega⟩, ⟨hDstLo, by omega⟩⟩
  have hPLen : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA hOL hM hP hdisj (by omega) hspP
  obtain ⟨-, -, -, -, hAmt, -, hVb, -, -, -, -, -, mS, mD, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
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
  have pV : u6.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have eC0 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  have eC1 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inl rfl) hM hP hdisj h8 hspM6 hTS
    have v2 : s2.readU64 Vp = u6.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX c0 hVA hVM.symm (by decide) (by decide))
    have w1 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        u6.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) :=
      takeShares_frame h8 hTS _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Apart; rw [hQ, c1]; omega) (by unfold Apart; rw [hS, c1]; omega) (by unfold Apart; rw [c0, c1]; omega)
    have hc : fld s' market (0:UInt8) R_CASH = fld u6 market (0:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC0]
    rw [v3, v2, pV] at hAmt hVb
    have e0 : fld u6 market (0:UInt8) R_CASH = fld s market (0:UInt8) R_CASH := by unfold fld; rw [p0]
    rw [e0] at hc hAmtC
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega),
        takeShares_frame h8 hTS Wp (by omega) (by omega) (by omega) (by omega) (by omega)
          (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨hAmtC, hc, hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · exact absurd rfl hne
      · unfold fld; rw [eC1, w1, p1]
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inr rfl) hM hP hdisj h8 hspM6 hTS
    have v2 : s2.readU64 Vp = u6.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX c1 hVA hVM.symm (by decide) (by decide))
    have w0 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        u6.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) :=
      takeShares_frame h8 hTS _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Apart; rw [hQ, c0]; omega) (by unfold Apart; rw [hS, c0]; omega) (by unfold Apart; rw [c1, c0]; omega)
    have hc : fld s' market (1:UInt8) R_CASH = fld u6 market (1:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC1]
    rw [v3, v2, pV] at hAmt hVb
    have e1 : fld u6 market (1:UInt8) R_CASH = fld s market (1:UInt8) R_CASH := by unfold fld; rw [p1]
    rw [e1] at hc hAmtC
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega),
        takeShares_frame h8 hTS Wp (by omega) (by omega) (by omega) (by omega) (by omega)
          (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨hAmtC, hc, hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · unfold fld; rw [eC0, w0, p0]
      · exact absurd rfl hne

end Loanr.Proofs.VMWithdraw
