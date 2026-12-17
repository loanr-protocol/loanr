/-
  loanr proofs, part 22: Borrow moves the vault's token balance and the reserve's tracked
  cash by the same amount, source level plus lean-svm's SPL Token CPI spec.
-/
import LoanrProofs.BorrowFinal

namespace Loanr.Proofs.VaultBorrow
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Borrow Loanr.Proofs.Accrue
open Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame Loanr.Proofs.BorrowFinal

/-- All preconditions of lean-svm's compiled PDA-signed transferChecked spec
    (tokenTransferCheckedSigned_general_ok) at the CPI state s. -/
def TransferOutPre (s : SvmState) (tokProg source mint dest auth : AccountView) (seed : Ptr) : Prop :=
  ∃ (progId : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave progId hCpi ∧ s.cpiHandler = hCpi ∧
    449 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64 ∧ accKey s tokProg = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ source.toNat ∧
    source.toNat + 88 + (s.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dest.toNat ∧
    dest.toNat + 88 + (s.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mint.toNat ∧ mint.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ seed.toNat ∧ seed.toNat + 32 < 2 ^ 64 ∧
    accKey s source ≠ accKey s dest ∧ spansDisjoint source 253 dest 253

set_option maxHeartbeats 4000000 in
/-- VB1. Every successful Borrow: on the final state s', the reserve's tracked cash is
    (cash before) - amount, the vault token account's SPL balance before the handler's
    writes was at least amount, and the vault's balance on s' is (balance before) - amount.
    So cash and the vault balance drop by the same amount. The vault's balance is read
    from the vault account's bytes; its change comes from lean-svm's compiled SPL Token
    transfer spec under CpiPolicyAgave (assumed, not proved here). Hypotheses: layout as
    BF1, the vault account 500+ bytes from market and position, and the signed-transfer
    preconditions at the CPI state (TransferOutPre). -/
theorem handleBorrow_vault_cash {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (t s1 s2 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      fld s' market a R_CASH = fld t market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance t vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance t vault).toNat - amount.toNat := by
  obtain ⟨market, pos, _, _, tokenProg, vault, mint, userTok, auth, a, _, amount, _, t, s1, s2,
    hle, n1, n2, hs, hRW, hT⟩ := handleBorrow_final h
  refine ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, t, s1, s2, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hUM hVP hUP hSp hSpHi hPre
  obtain ⟨progId, hCpi, hPol, hHand, hSpLo2, hSpHi2, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  have hTP : TransferPre s2 tokenProg vault userTok :=
    ⟨progId, hCpi, hPol, hHand, hTokLo, by omega, hTokId, ⟨hSrcLo, by omega⟩, ⟨hDstLo, by omega⟩⟩
  obtain ⟨-, -, -, -, hAmt, -, hVb, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
    hSpLo2 hSpHi2 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hSeedLo hSeedNW hDistinct hSlotsDisj hT
  unfold splBalance at hAmt hVb ⊢
  generalize hVp : AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hAmt hVb ⊢
  have hVD : (AccountView.dataPtr vault).toNat = vault.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hVA : Vp.toNat = vault.toNat + 152 := by
    rw [← hVp, u64_add_toNat_noWrap (by rw [hVD]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega), hVD]; rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have G := requireWithinBorrowLimit_fr (by omega) hRW
  have v2 : s2.readU64 Vp = s1.readU64 Vp := G.2.2 Vp (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 88 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) hC hB hR hD hle n1 n2
    obtain ⟨-, -, k3, -⟩ := core
    have eC := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    rw [v2, v1] at hAmt hVb
    refine ⟨by unfold fld; rw [eC, hs, k3], hAmt, ?_⟩
    rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 104 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) hC hB hR hD hle n1 n2
    obtain ⟨-, -, k3, -⟩ := core
    have eC := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    rw [v2, v1] at hAmt hVb
    refine ⟨by unfold fld; rw [eC, hs, k3], hAmt, ?_⟩
    rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]

end Loanr.Proofs.VaultBorrow

#print axioms Loanr.Proofs.VaultBorrow.handleBorrow_vault_cash
