/-
  loanr proofs, part 24: Deposit moves the vault's token balance and the reserve's tracked
  cash by the same amount, source level plus lean-svm's SPL Token CPI spec.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Deposit
import LoanrProofs.VaultFrame

namespace Loanr.Proofs.VaultDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit
open Loanr.Proofs.LiquidatePost Loanr.Proofs.VaultFrame

set_option maxHeartbeats 4000000 in
/-- D3 (source level, exact, linked). As D1, plus the user-signed transfer of exactly
    amount from the user's token account into the vault, from the state s0 to t. -/
theorem handleDeposit_linked {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (s0 t : SvmState),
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
  iterate 27 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  split at h
  · iterate 2 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
    bind_head_is h tokenTransferChecked
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v1, u1, hc1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    obtain ⟨v2, u2, hc2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v3, u3, hc3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hT, n1, n2, n3, rfl⟩
  · iterate 3 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
    bind_head_is h tokenTransferChecked
    have hn := (bind_ok_iff _ _ _ _ _).mp h
    clear h
    obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v1, u1, hc1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    obtain ⟨v2, u2, hc2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    obtain ⟨v3, u3, hc3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hT, n1, n2, n3, rfl⟩


set_option maxHeartbeats 4000000 in
/-- VD1. Every successful Deposit, from the state s0 just before its transfer to the final
    state s': tracked cash grows by exactly amount, the vault's SPL balance grows by exactly
    amount, so if cash <= vault balance at s0 it still holds at s' and the surplus
    (vault - cash) is unchanged. The balance change comes from lean-svm's SPL Token spec
    under CpiPolicyAgave (assumed). Hypotheses: asset 0 or 1, market and position in
    account memory and 500+ bytes apart, both token accounts 500+ bytes from them, and the
    transfer preconditions at s0 (TransferInPre). -/
theorem handleDeposit_vault_cash {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      fld s' market a R_CASH = fld s0 market a R_CASH + amount.toNat ∧
      (splBalance s' vault).toNat = (splBalance s0 vault).toNat + amount.toNat ∧
      (fld s0 market a R_CASH ≤ (splBalance s0 vault).toNat →
        fld s' market a R_CASH ≤ (splBalance s' vault).toNat ∧
        (splBalance s' vault).toNat - fld s' market a R_CASH =
          (splBalance s0 vault).toNat - fld s0 market a R_CASH) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, s0, t, hT,
    n1, n2, n3, hs⟩ := handleDeposit_linked h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVLo : ACC_MEM_LO.toNat ≤ vault.toNat := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, hDstLo, -⟩ := hPre; exact hDstLo
  have TF := transfer_in_facts hPre hT
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  rcases ha with rfl | rfl
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hc : fld s' market (0:UInt8) R_CASH = fld s0 market (0:UInt8) R_CASH + amount.toNat := by
      unfold fld; rw [k1, eC]
    have hv : (s'.readU64 Vp).toNat = (s0.readU64 Vp).toNat + amount.toNat := by rw [v1]; exact hVb
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hc : fld s' market (1:UInt8) R_CASH = fld s0 market (1:UInt8) R_CASH + amount.toNat := by
      unfold fld; rw [k1, eC]
    have hv : (s'.readU64 Vp).toNat = (s0.readU64 Vp).toNat + amount.toNat := by rw [v1]; exact hVb
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩

end Loanr.Proofs.VaultDeposit

#print axioms Loanr.Proofs.VaultDeposit.handleDeposit_vault_cash
