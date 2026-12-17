/-
  loanr proofs, vault movement tied to instruction data: Repay.
  Copies of the linked/pin proofs with one more conjunct; the originals are unchanged.
-/
import LoanrProofs.VaultRun

namespace Loanr.Proofs.VMRepay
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
/-- Helper for VM: the linked front of Repay with the instruction-data value pinned. -/
theorem handleRepay_linked_amt {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (req debt now : UInt64)
      (u1 u2 u4 t : SvmState),
      (req = s.readU64 (ix + 2) ∧ debt = u4.readU64 (pos + (ABI.accDataOffset + posDebtOff a))) ∧ (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault payerTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      refreshDebt market pos a u2 = .ok () u4 ∧
      u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      let pay := if req ≥ debt then debt else req
      tokenTransferChecked tokenProg payerTok mint vault payer pay (decimals a) u4 = .ok () t ∧
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (debt - pay)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) pay)
      (t2.readU64 C).toNat + pay.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 C (t2.readU64 C + pay) := by
  unfold handleRepay at h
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
  obtain ⟨⟨⟩, u4, hR, h⟩ := hn
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  dsimp only at h
  replace h := (SvmPeel.bind_require_ok h).2
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, t, hT, h⟩ := hn
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨v, t3, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hno, hv, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst hv ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  subst hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, t, ⟨rfl, rfl⟩, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA, hR, hOL, hT, hno, rfl⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM2 (Repay, entry to exit, tied to the instruction data). As VE2, plus: pay = min(req, debt), where req is the u64 in the instruction data (bytes 2..9) and debt is the position's refreshed debt in that asset at the transfer state. So a Repay never pulls more than the payer asked for, nor more than the debt. -/
theorem handleRepay_vault_move {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      (∃ req debt : UInt64, req = s.readU64 (ix + 2) ∧ debt = u4.readU64 (pos + (ABI.accDataOffset + posDebtOff a)) ∧ pay = (if req ≥ debt then debt else req)) ∧ (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + pay.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + pay.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
        splMint s' payerTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, req, debt, now, u1, u2, u4, t,
    hTie, hPin, hK, hN, hA, hR, hOL, hT, hno, hs⟩ := handleRepay_linked_amt h
  refine ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, (if req ≥ debt then debt else req), u4, ⟨req, debt, hTie.1, hTie.2, rfl⟩, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre hsp hspM hspP hspV
  generalize hpay : (if req ≥ debt then debt else req) = pay at hT hno hs ⊢
  have hVNW5 : vault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have FRf := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) ha hP
    (by have := FN.1; have := FA.1; omega) (fun q hq => hq.2) hR
  have FR := FN.trans (FA.trans FRf)
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      u4.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => FR.2.2 q hq hq16 ⟨h1, h2⟩
  have TF := transfer_in_facts hPre hT
  have hPLen : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA hOL hM hP hdisj (by omega) hspP
  have hUV : (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      splMint s' payerTok = splMint s' vault := by
    intro hUP
    have hU2 : payerTok.toNat + 200 < 2 ^ 64 := by
      obtain ⟨_, _, -, -, -, -, -, -, -, -, hSrcNW, -⟩ := hPre; omega
    have mm := transfer_in_mint hPre hT
    rcases ha with rfl | rfl
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega)]
      exact mm
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega)]
      exact mm
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have pV : u4.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have eC0 := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
  have eC1 := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 88 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        c0 hB hR0 hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w1 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k3, eC0, p0], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPLen, hUV⟩
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · unfold fld; rw [w1, eC1, p1]
  · have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 104 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        c1 hB hR1 hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w0 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k3, eC1, p1], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPLen, hUV⟩
    rcases hb with rfl | rfl
    · unfold fld; rw [w0, eC0, p0]
    · exact absurd rfl hne

end Loanr.Proofs.VMRepay
