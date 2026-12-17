/-
  loanr proofs, part 45: solvency gap 2 closed. The other asset's vault Wo is a different
  account from every account a token-moving handler touches, proved from the program's own
  checks: the market's data length (checkMarket), the position's data length
  (openOrCheckPosition), the stored vault key the handler matched (checkTokenAccounts), and the
  mints the SPL transfer leaves on the user's token account and the vault. Then each handler's
  vault ledger step (VStep) holds with no apartness hypothesis on Wo beyond the runtime layout.
-/
import LoanrProofs.SolvencyGoals

namespace Loanr.Proofs.Gap2
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.VaultRun Loanr.Proofs.SolvencyGoals

/-- What makes Wo the market's vault for the other asset bo (market facts, set at Init:
    InitVaults.handleInit_vaults_empty stores the two vault keys and proves they differ,
    checkVault proves each vault's data length and mint). Ma and Mb are the two reserves' mints. -/
def OtherVaultFacts (s s' : SvmState) (market vault Wo : AccountView) (a bo : UInt8) (Ma Mb : Pubkey) : Prop :=
  bo ≠ a ∧
  s.readU64 (Wo + ABI.accDataLenOffset) = TOKEN_ACCOUNT_SIZE ∧
  readPubkey s (AccountView.keyPtr Wo) = readPubkey s (AccountView.dataPtr market + vaultOff bo) ∧
  readPubkey s (AccountView.dataPtr market + vaultOff a) ≠ readPubkey s (AccountView.dataPtr market + vaultOff bo) ∧
  splMint s' vault = Ma ∧ splMint s' Wo = Mb ∧ Ma ≠ Mb

/-- G2a. Wo is not an account whose data length is POS_SIZE. -/
theorem otherVault_ne_pos {s s' : SvmState} {market vault Wo X : AccountView} {a bo : UInt8} {Ma Mb : Pubkey}
    (hX : s.readU64 (X + ABI.accDataLenOffset) = POS_SIZE)
    (hF : OtherVaultFacts s s' market vault Wo a bo Ma Mb) : Wo ≠ X := by
  intro e
  obtain ⟨-, hWl, -⟩ := hF
  rw [e, hX] at hWl
  exact absurd hWl (by decide)

/-- G2b. Gap 2 (address part) from the program's checks: OtherVaultDistinct. -/
theorem otherVault_distinct_of_checks {s s' : SvmState} {market pos vault userTok Wo : AccountView}
    {a bo : UInt8} {Ma Mb : Pubkey}
    (hK : VaultKeyOK s market vault userTok a)
    (hP : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE)
    (hUV : userTok ≠ pos → splMint s' userTok = splMint s' vault)
    (hF : OtherVaultFacts s s' market vault Wo a bo Ma Mb) :
    OtherVaultDistinct market pos vault userTok Wo := by
  have hNP := otherVault_ne_pos hP hF
  obtain ⟨hK1, -, hK3⟩ := hK
  obtain ⟨-, hWl, hWk, hSN, hVm, hWm, hM⟩ := hF
  refine ⟨?_, hNP, ?_, ?_⟩
  · intro e
    rw [e, hK3] at hWl
    exact absurd hWl (by decide)
  · intro e
    rw [e] at hWk
    exact hSN (hK1.trans hWk)
  · intro e
    by_cases hq : userTok = pos
    · exact hNP (e.trans hq)
    · apply hM
      rw [← hVm, ← hWm, e, hUV hq]

set_option maxHeartbeats 4000000 in
/-- G2-Deposit. Gap 2 closed for Deposit: the vault ledger step holds for the market's other vault Wo
    given only the runtime layout fact and the market's vault facts; Wo ≠ each touched account is
    proved (otherVault_distinct_of_checks). -/
theorem handleDeposit_vstep_closed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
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
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hPin, hK, H⟩ := handleDeposit_vault_entry_pin h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hPin, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' Wo bo Ma Mb hWL hWN hWs hL hF hWo
    obtain ⟨E1, E2, E3, EW, hPL, hUVc⟩ := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨d1, d2, d3, d4⟩ := otherVault_distinct_of_checks hK hPL
      (fun hne => hUVc (hL userTok (by simp) pos (by simp) hne)) hF
    have w0 := hL Wo (by simp) market (by simp) d1
    have w1 := hL Wo (by simp) pos (by simp) d2
    have w2 := hL Wo (by simp) vault (by simp) d3
    have w3 := hL Wo (by simp) userTok (by simp) d4
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.inflow a amount.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- G2-Repay. Gap 2 closed for Repay: the vault ledger step holds for the market's other vault Wo
    given only the runtime layout fact and the market's vault facts; Wo ≠ each touched account is
    proved (otherVault_distinct_of_checks). -/
theorem handleRepay_vstep_closed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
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
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, payerTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hPin, hK, H⟩ := handleRepay_vault_entry_pin h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hPin, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' Wo bo Ma Mb hWL hWN hWs hL hF hWo
    obtain ⟨E1, E2, E3, EW, hPL, hUVc⟩ := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨d1, d2, d3, d4⟩ := otherVault_distinct_of_checks hK hPL
      (fun hne => hUVc (hL payerTok (by simp) pos (by simp) hne)) hF
    have w0 := hL Wo (by simp) market (by simp) d1
    have w1 := hL Wo (by simp) pos (by simp) d2
    have w2 := hL Wo (by simp) vault (by simp) d3
    have w3 := hL Wo (by simp) payerTok (by simp) d4
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.inflow a pay.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- G2-Borrow. Gap 2 closed for Borrow: the vault ledger step holds for the market's other vault Wo
    given only the runtime layout fact and the market's vault facts; Wo ≠ each touched account is
    proved (otherVault_distinct_of_checks). -/
theorem handleBorrow_vstep_closed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hPin, hK, H⟩ := handleBorrow_vault_entry_pin h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hPin, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 => by
    intro C V C' V' hC hV hV' Wo bo Ma Mb hWL hWN hWs hL hF hWo
    obtain ⟨E0, E1, -, E2, E3, EW, hPL, hUVc⟩ := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    obtain ⟨d1, d2, d3, d4⟩ := otherVault_distinct_of_checks hK hPL
      (fun hne => hUVc) hF
    have w0 := hL Wo (by simp) market (by simp) d1
    have w1 := hL Wo (by simp) pos (by simp) d2
    have w2 := hL Wo (by simp) vault (by simp) d3
    have w3 := hL Wo (by simp) userTok (by simp) d4
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- G2-Withdraw. Gap 2 closed for Withdraw: the vault ledger step holds for the market's other vault Wo
    given only the runtime layout fact and the market's vault facts; Wo ≠ each touched account is
    proved (otherVault_distinct_of_checks). -/
theorem handleWithdraw_vstep_closed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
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
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, vault, userTok, Wo] →
          OtherVaultFacts s s' market vault Wo a bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hPin, hK, H⟩ := handleWithdraw_vault_entry_pin h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hPin, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 => by
    intro C V C' V' hC hV hV' Wo bo Ma Mb hWL hWN hWs hL hF hWo
    obtain ⟨E0, E1, -, E2, E3, EW, hPL, hUVc⟩ := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    obtain ⟨d1, d2, d3, d4⟩ := otherVault_distinct_of_checks hK hPL
      (fun hne => hUVc) hF
    have w0 := hL Wo (by simp) market (by simp) d1
    have w1 := hL Wo (by simp) pos (by simp) d2
    have w2 := hL Wo (by simp) vault (by simp) d3
    have w3 := hL Wo (by simp) userTok (by simp) d4
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- G2-Liquidate. Gap 2 closed for Liquidate: the vault ledger step holds for the market's other vault Wo
    given only the runtime layout fact and the market's vault facts; Wo ≠ each touched account is
    proved (otherVault_distinct_of_checks). -/
theorem handleLiquidate_vstep_closed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V da = (splBalance s dVault).toNat → V' da = (splBalance s' dVault).toNat →
        ∀ (Wo : AccountView) (bo : UInt8) (Ma Mb : Pubkey), ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          LayoutApart [market, pos, dVault, liqDTok, Wo, liqPos] →
          OtherVaultFacts s s' market dVault Wo da bo Ma Mb →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hPin, hK, H⟩ := handleLiquidate_vault_entry_pin h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hPin, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 => by
    intro C V C' V' hC hV hV' Wo bo Ma Mb hWL hWN hWs hL hF hWo
    obtain ⟨E1, E2, E3, EW, hPL, hQL, hUVc⟩ := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
    obtain ⟨d1, d2, d3, d4⟩ := otherVault_distinct_of_checks hK hPL
      (fun hne => hUVc) hF
    have d5 := otherVault_ne_pos hQL hF
    have w0 := hL Wo (by simp) market (by simp) d1
    have w1 := hL Wo (by simp) pos (by simp) d2
    have w2 := hL Wo (by simp) liqPos (by simp) d5
    have w3 := hL Wo (by simp) liqDTok (by simp) d4
    have w4 := hL Wo (by simp) dVault (by simp) d3
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3 w4]
    exact VStep.inflow da repayReq.toNat x1 (by rw [(hC da x1).1, (hC da x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

end Loanr.Proofs.Gap2
