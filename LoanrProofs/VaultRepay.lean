/-
  loanr proofs, part 25: Repay moves the vault's token balance and the reserve's tracked
  cash by the same amount, source level plus lean-svm's SPL Token CPI spec.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Repay
import LoanrProofs.VaultFrame

namespace Loanr.Proofs.VaultRepay
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Repay
open Loanr.Proofs.LiquidatePost Loanr.Proofs.VaultFrame

set_option maxHeartbeats 4000000 in
/-- P3 (source level, exact, linked). As P1, plus the user-signed transfer of exactly pay
    from the payer's token account into the vault, from the state s0 to t. -/
theorem handleRepay_linked {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (req debt : UInt64)
      (s0 t : SvmState),
      let pay := if req ≥ debt then debt else req
      tokenTransferChecked tokenProg payerTok mint vault payer pay (decimals a) s0 = .ok () t ∧
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (debt - pay)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) pay)
      (t2.readU64 C).toNat + pay.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 C (t2.readU64 C + pay) := by
  unfold handleRepay at h
  iterate 22 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h tokenTransferChecked
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, t, hT, h⟩ := hn
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨v, t3, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hno, hv, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst hv ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  subst hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, t, hT, hno, rfl⟩


set_option maxHeartbeats 4000000 in
/-- VR1. Every successful Repay, from the state s0 just before its transfer to the final
    state s': with pay = min(requested, debt), tracked cash grows by exactly pay and the
    vault's SPL balance grows by exactly pay, so cash <= vault balance is kept and the
    surplus (vault - cash) is unchanged. Same assumptions as VD1. -/
theorem handleRepay_vault_cash {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (s0 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre s0 tokenProg payerTok mint vault payer →
      fld s' market a R_CASH = fld s0 market a R_CASH + pay.toNat ∧
      (splBalance s' vault).toNat = (splBalance s0 vault).toNat + pay.toNat ∧
      (fld s0 market a R_CASH ≤ (splBalance s0 vault).toNat →
        fld s' market a R_CASH ≤ (splBalance s' vault).toNat ∧
        (splBalance s' vault).toNat - fld s' market a R_CASH =
          (splBalance s0 vault).toNat - fld s0 market a R_CASH) := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, req, debt, s0, t, hT, hno, hs⟩ :=
    handleRepay_linked h
  refine ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, (if req ≥ debt then debt else req), s0, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre
  generalize hpay : (if req ≥ debt then debt else req) = pay at hT hno hs ⊢
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have TF := transfer_in_facts hPre hT
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  rcases ha with rfl | rfl
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 88 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        hC hB hR hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hc : fld s' market (0:UInt8) R_CASH = fld s0 market (0:UInt8) R_CASH + pay.toNat := by
      unfold fld; rw [k3, eC]
    have hv : (s'.readU64 Vp).toNat = (s0.readU64 Vp).toNat + pay.toNat := by rw [v1]; exact hVb
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 104 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        hC hB hR hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hc : fld s' market (1:UInt8) R_CASH = fld s0 market (1:UInt8) R_CASH + pay.toNat := by
      unfold fld; rw [k3, eC]
    have hv : (s'.readU64 Vp).toNat = (s0.readU64 Vp).toNat + pay.toNat := by rw [v1]; exact hVb
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩

end Loanr.Proofs.VaultRepay

#print axioms Loanr.Proofs.VaultRepay.handleRepay_vault_cash
