/-
  loanr proofs, vault movement tied to instruction data: Deposit.
  Copies of the linked/pin proofs with one more conjunct; the originals are unchanged.
-/
import LoanrProofs.VaultRun

namespace Loanr.Proofs.VMDeposit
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
/-- Helper for VM: the linked front of Deposit with the instruction-data value pinned. -/
theorem handleDeposit_share_link_amt {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (m s0 t : SvmState) (now : UInt64) (u1 u2 u3 : SvmState),
      amount = s.readU64 (ix + 2) ∧ (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      openOrCheckPosition pos market user progId true u2 = .ok () u3 ∧
      requireOwner pos user u3 = .ok () m ∧
      total = m.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) ∧
      (8 ≤ m.stackSp.toNat → ∀ p : UInt64, m.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 →
        s0.readU64 p = m.readU64 p) ∧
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
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u2, hA0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, u3, hO, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, m, hOw, h⟩ := hn
  unfold rd AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨tot, m1, hrd, h⟩ := hn
  try unfold rd AccountView.readDataU64 at hrd
  obtain ⟨htot, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hrd
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨A, m2, hA, h⟩ := hn
  obtain ⟨rfl, -⟩ := totalAssets_ok hA
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨na, m3, hc, h⟩ := hn
  obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
  split at h
  · obtain ⟨sh, m4, hp, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hp
    have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold wr AccountView.writeDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v1, u1, hc1, h⟩ := hn
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v2, u2, hc2, h⟩ := hn
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v3, u3, hc3, h⟩ := hn
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA0, hO, hOw, htot, fun _ _ _ _ => rfl, hT, n1, n2, n3, rfl⟩
  · obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨sh, m4, hmd, h⟩ := hn
    have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold wr AccountView.writeDataU64 at h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v1, u1, hc1, h⟩ := hn
    obtain ⟨n1, hv1, -, e1⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc1
    subst hv1 e1
    replace h := SvmPeel.bind_rawStoreU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v2, u2, hc2, h⟩ := hn
    obtain ⟨n2, hv2, -, e2⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc2
    subst hv2 e2
    replace h := SvmPeel.bind_rawStoreU64_ok h
    replace h := SvmPeel.bind_rawLoadU64_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨v3, u3, hc3, h⟩ := hn
    obtain ⟨n3, hv3, -, e3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc3
    subst hv3 e3
    have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
    subst hs
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA0, hO, hOw, htot,
      fun hsp p hp hp16 => (mulDivDown_fr hsp hmd).1.2.2 p hp hp16, hT, n1, n2, n3, rfl⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VM1 (Deposit, entry to exit, tied to the instruction data). As VE1 (handleDeposit_vault_entry_pin), plus: the amount moved into the vault and added to tracked cash is exactly the u64 amount in the instruction data (bytes 2..9). -/
theorem handleDeposit_vault_move {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      amount = s.readU64 (ix + 2) ∧ (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + amount.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
        splMint s' userTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t,
    now, u1, u2, u3, hTie, hPin, hK, hN, hA, hO, hOw, -, hfr, hT, n1, n2, n3, hs⟩ := handleDeposit_share_link_amt h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hTie, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre hsp hspM hspP hspV
  have hVNW5 : vault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  have FR := dep_front_SF hN hA hO hOw hM hP (by omega)
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      s0.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => by
    rw [hfr (by have := FR.1; omega) q (by have := FR.2.1; omega) hq16, FR.2.2 q hq hq16 ⟨h1, h2⟩]
  have TF := transfer_in_facts hPre hT
  have hPL : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA (openOrCheck_len hO) hM hP hdisj (by omega) hspP
  have hUV : (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      splMint s' userTok = splMint s' vault := by
    intro hUP
    have hU2 : userTok.toNat + 200 < 2 ^ 64 := by
      obtain ⟨_, _, -, -, -, -, -, -, -, -, hSrcNW, -⟩ := hPre; omega
    have mm := transfer_in_mint hPre hT
    rcases ha with rfl | rfl
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega)]
      exact mm
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega)]
      exact mm
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have pV : s0.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  rcases ha with rfl | rfl
  · have hC := c0
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have eC1 := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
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
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k1, eC, p0], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPL, hUV⟩
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · unfold fld; rw [w1, eC1, p1]
  · have hC := c1
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have eC0 := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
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
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k1, eC, p1], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPL, hUV⟩
    rcases hb with rfl | rfl
    · unfold fld; rw [w0, eC0, p0]
    · exact absurd rfl hne

end Loanr.Proofs.VMDeposit
