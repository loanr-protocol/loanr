/-
  loanr proofs (Dec 16 2026): the InitMarket audit trail in one place, and the run-level
  solvency theorem restated with the InitMarket facts attached.
-/
import LoanrProofs.InitFull
import LoanrProofs.SolvRun

namespace Loanr.Proofs.InitAudit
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
open Loanr.Proofs.GlobalShares Loanr.Proofs.ShareKeep Loanr.Proofs.InitOnce Loanr.Proofs.ShareKeepW
open Loanr.Proofs.LiqLinks Loanr.Proofs.InitShares Loanr.Proofs.InitRun Loanr.Proofs.Joint
open Loanr.Proofs.Gap2 Loanr.Proofs.Gap3 Loanr.Proofs.InitVaults Loanr.Proofs.InitCash
open Loanr.Proofs.SolvRun Loanr.Proofs.InitFull

variable {K : Type} [DecidableEq K]

/-- IA1. Supplier assets (cash + borrows - protocol reserve) of both reserves are 0 right after InitMarket. -/
theorem handleInit_assets_zero {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') (hM : a0.toNat + 500 < 2 ^ 64) :
    ∀ b : UInt8, (b = 0 ∨ b = 1) →
      assets (fld s' a0 b R_CASH) (fld s' a0 b R_BORROWS) (fld s' a0 b R_RESERVES) = 0 := by
  intro b hb
  obtain ⟨c1, c2, c3, -⟩ := handleInit_zero_full h hM b hb
  rw [c1, c2, c3]; rfl

/-- IA2. InitMarket cannot run twice on the same market account back to back: after one
    successful InitMarket the magic word is MARKET_MAGIC, and InitMarket needs it to be 0. -/
theorem handleInit_not_twice {a0 : AccountView} {progId ix ixLen progId2 ix2 ixLen2 : UInt64}
    {s s' s'' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') (hM : a0.toNat + 500 < 2 ^ 64)
    (h2 : handleInit a0 progId2 ix2 ixLen2 s' = .ok () s'') : False := by
  have e1 := handleInit_magic h hM
  have e2 := handleInit_fresh h2
  rw [e1] at e2
  exact market_magic_ne_zero e2

set_option maxHeartbeats 4000000 in
/-- IA3 (InitMarket audit trail). Every successful InitMarket on market a0: the market was
    fresh (magic 0) before; after it, magic is MARKET_MAGIC and both reserves have cash,
    borrows, protocol reserve and total shares at 0 (so supplier assets are 0); and, for the
    pinned Init accounts under the runtime preconditions of handleInit_ledger_zero, both vault
    balances are 0, the stored vault keys are those vaults, and the two stored keys differ
    when the two vault accounts differ. -/
theorem loanr_init_audit {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = 0 ∧
    (a0.toNat + 500 < 2 ^ 64 →
      s'.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧
      ∀ b : UInt8, (b = 0 ∨ b = 1) →
        fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_BORROWS = 0 ∧ fld s' a0 b R_RESERVES = 0 ∧
        fld s' a0 b R_SHARES = 0 ∧
        assets (fld s' a0 b R_CASH) (fld s' a0 b R_BORROWS) (fld s' a0 b R_RESERVES) = 0) ∧
    ∃ (auth solVault usdcVault solMint usdcMint tokenProg : AccountView),
      Chain6 s a0 auth solVault usdcVault solMint usdcMint tokenProg ∧
      ∀ (pid : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave pid hCpi → s.cpiHandler = hCpi →
      1000 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x ∈ [a0, auth, solVault, usdcVault, solMint, usdcMint, tokenProg],
        ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat + 500 < 2 ^ 64) →
      (solVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ solVault.toNat) →
      (usdcVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ usdcVault.toNat) →
      accKey s tokenProg = splTokenProgId →
      (∀ b : UInt8, (b = 0 ∨ b = 1) →
        (splBalance s' (if b = 0 then solVault else usdcVault)).toNat = 0 ∧
        readPubkey s' (AccountView.dataPtr a0 + vaultOff b) =
          readPubkey s' (AccountView.keyPtr (if b = 0 then solVault else usdcVault))) ∧
      ((s.readU8 solVault = ABI.nonDupMarker → s.readU8 usdcVault = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr solVault) = readPubkey s (AccountView.keyPtr usdcVault) →
        solVault = usdcVault) →
       readPubkey s' (AccountView.dataPtr a0 + vaultOff 0) ≠ readPubkey s' (AccountView.dataPtr a0 + vaultOff 1)) := by
  refine ⟨handleInit_fresh h, fun hM => ⟨handleInit_magic h hM, fun b hb => ?_⟩, ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := handleInit_zero_full h hM b hb
    exact ⟨c1, c2, c3, c4, handleInit_assets_zero h hM b hb⟩
  · obtain ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, hPin, F⟩ := handleInit_ledger_zero h
    refine ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, hPin, ?_⟩
    intro pid hCpi hPol hHand hSp1 hSp2 hAcc hDS hDU hTok
    obtain ⟨E, E5⟩ := F pid hCpi hPol hHand hSp1 hSp2 hAcc hDS hDU hTok
    exact ⟨fun b hb => ⟨(E b hb).2.2.1, (E b hb).2.2.2⟩, E5⟩

set_option maxHeartbeats 8000000 in
/-- SR-MAIN+ (run-level solvency with the InitMarket audit attached). Same hypotheses as
    loanr_full_solvency plus the market sitting 500+ bytes below the top of memory. Conclusion:
    FullSolvency after n ledger steps, and at the ledger start the market was fresh before
    InitMarket, is marked after it, every reserve accounting field is 0 (supplier assets 0),
    and the ledger cash, vault balance and total shares are 0. -/
theorem loanr_full_solvency_init
    (mag : Nat → Pubkey → UInt64) (shr : Nat → K → UInt64) (mk : Nat → K → Pubkey)
    (hw0 : ∀ p, shr 0 p = 0) (n0 : Nat) (hsw : ∀ i < n0, ProgStep mag shr mk i)
    {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (hI : handleInit a0 progId ix ixLen s = .ok () s')
    (hR : mag n0 (readPubkey s' (AccountView.keyPtr a0)) = s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)))
    (L : Ledger K) (mg : Nat → K → UInt64)
    (hL : InitLedgerEv L s s' a0)
    (hL0 : ∀ k (b : UInt8), (b = 0 ∨ b = 1) → L.shares 0 k b ≠ 0 →
      mk n0 k = readPubkey s' (AccountView.keyPtr a0) ∧ shr n0 k ≠ 0)
    (n : Nat) (hs : ∀ i < n, SolvStep L mg i) (hM : a0.toNat + 500 < 2 ^ 64) :
    FullSolvency L n ∧
    s.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = 0 ∧
    s'.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧
    ∀ b : UInt8, (b = 0 ∨ b = 1) →
      fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_BORROWS = 0 ∧ fld s' a0 b R_RESERVES = 0 ∧
      fld s' a0 b R_SHARES = 0 ∧
      assets (fld s' a0 b R_CASH) (fld s' a0 b R_BORROWS) (fld s' a0 b R_RESERVES) = 0 ∧
      L.cash 0 b = 0 ∧ L.vault 0 b = 0 ∧ L.total 0 b = 0 := by
  refine ⟨loanr_full_solvency mag shr mk hw0 n0 hsw hI hR L mg hL hL0 n hs, handleInit_fresh hI,
    handleInit_magic hI hM, fun b hb => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := handleInit_zero_full hI hM b hb
  obtain ⟨-, Z⟩ := initZero_of_init hI hL
  obtain ⟨z1, z2, z3⟩ := Z b hb
  exact ⟨c1, c2, c3, c4, handleInit_assets_zero hI hM b hb, z1, z2, z3⟩

end Loanr.Proofs.InitAudit
