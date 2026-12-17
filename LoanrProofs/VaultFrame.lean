/-
  loanr proofs, part 23: shared frame facts for the vault and cash proofs.
-/
import LoanrProofs.LiquidatePost
import LoanrProofs.Withdraw

namespace Loanr.Proofs.VaultFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Program
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame Loanr.Proofs.CpiFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.Withdraw

/-- The SPL balance field of a token account sits 152 bytes into the account. -/
theorem vault_addr (acc : AccountView) (h : acc.toNat + 160 < 2 ^ 64) :
    (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF).toNat = acc.toNat + 152 := by
  have hD : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  rw [u64_add_toNat_noWrap (by omega), hD, h64]

/-- The user-signed transfer into dest (lean-svm's compiled SPL Token spec under
    CpiPolicyAgave): dest's balance grows by exactly amt, with no overflow, and every
    account-memory read clear of the two token accounts is unchanged. -/
theorem transfer_in_facts {tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s0 t : SvmState}
    (hPre : TransferInPre s0 tokProg src mint dst auth)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec s0 = .ok () t) :
    (splBalance t dst).toNat = (splBalance s0 dst).toNat + amt.toNat ∧
    ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ p.toNat) →
      (p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ p.toNat) → t.readU64 p = s0.readU64 p := by
  obtain ⟨_, _, hPol, hHand, hSpLo, hSpHi, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hDistinct, hSlotsDisj⟩ := hPre
  obtain ⟨-, -, -, -, -, hno, -, hVb, -⟩ := SplTokenSpecs.tokenTransferChecked_general_ok hPol hHand
    hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hDistinct hSlotsDisj hT
  exact ⟨by rw [hVb, u64_add_toNat_noWrap hno], fun p hp hp8 hs hd =>
    unsigned_transfer_read hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
      hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hT p hp hp8 hs hd⟩

set_option maxHeartbeats 4000000 in
/-- takeShares only writes the position's shares, the reserve's total shares and cash
    (plus stack below its entry stack pointer): any other 8-byte read at or above the
    entry stack pointer is unchanged. -/
theorem takeShares_frame {market pos : AccountView} {a : UInt8} {req amount : UInt64} {s s' : SvmState}
    (hsp8 : 8 ≤ s.stackSp.toNat)
    (h : takeShares market pos a req s = .ok amount s') (q : UInt64)
    (hq : s.stackSp.toNat ≤ q.toNat) (hq16 : q.toNat + 16 ≤ 2 ^ 64)
    (hQ8 : (pos + (ABI.accDataOffset + posSharesOff a)).toNat + 8 ≤ 2 ^ 64)
    (hS8 : (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))).toNat + 8 ≤ 2 ^ 64)
    (hC8 : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat + 8 ≤ 2 ^ 64)
    (aQ : Apart (pos + (ABI.accDataOffset + posSharesOff a)) q)
    (aS : Apart (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) q)
    (aC : Apart (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) q) :
    s'.readU64 q = s.readU64 q := by
  unfold takeShares rd wr at h
  svm_peel_all h
  obtain ⟨amt, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  obtain ⟨-, hs'⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hs'
  have hfr := sharesToAmount_frame h1
  rw [rd_wr_ne _ _ _ _ hC8 (by omega) aC, rd_wr_ne _ _ _ _ hS8 (by omega) aS,
    rd_wr_ne _ _ _ _ hQ8 (by omega) aQ]
  exact frame_read hfr hsp8 q hq hq16

end Loanr.Proofs.VaultFrame
