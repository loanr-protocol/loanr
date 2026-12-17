/-
  loanr proofs, part 18: Withdraw end state on the handler's FINAL state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Withdraw
import LoanrProofs.PayoutFrame

namespace Loanr.Proofs.WithdrawFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Withdraw Loanr.Proofs.PayoutFrame

set_option maxHeartbeats 4000000 in
/-- WD3 (source level, linked). Every successful Withdraw: takeShares s1 to s2, the
    borrow-limit check s2 to s3, and the signed transfer of amount starts from exactly s3. -/
theorem handleWithdraw_final {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (req now amount : UInt64)
      (bump : UInt8) (s1 s2 s3 : SvmState),
      takeShares market pos a req s1 = .ok amount s2 ∧
      requireWithinBorrowLimit market pos pS pU now s2 = .ok () s3 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s3 = .ok () s' := by
  unfold handleWithdraw at h
  iterate 26 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h takeShares
  obtain ⟨_, _, hT, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  bind_head_is h requireWithinBorrowLimit
  obtain ⟨⟨⟩, _, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, hRW, h⟩

set_option maxHeartbeats 4000000 in
/-- WD4 (source level, FINAL state). Every successful Withdraw, read on the handler's final
    state s' against the state s1 where takeShares started: 0 < shares <= held, 0 < amount
    <= cash, the position holds held - shares, the reserve's total shares drop by exactly
    shares, cash drops by exactly amount, borrows and the protocol reserve are unchanged.
    The borrow-limit check and the signed transfer out are proven not to touch these
    fields. Hypotheses: those of WD1 at s1; market and position in account memory and
    500+ bytes from the vault and user token accounts; at s2 (after takeShares) 544+ bytes
    of stack room and the stack below account memory; TransferPre at the transfer. -/
theorem handleWithdraw_final_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (req amount : UInt64) (s1 s2 s3 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      8 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ market.toNat →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferPre s3 tokenProg vault userTok →
      ∃ shares : UInt64,
        shares = (if (req == ALL) = true then s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) ∧
        0 < shares.toNat ∧
        shares.toNat ≤ (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
        0 < amount.toNat ∧ amount.toNat ≤ fld s1 market a R_CASH ∧
        shares.toNat ≤ fld s1 market a R_SHARES ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
        fld s' market a R_SHARES = fld s1 market a R_SHARES - shares.toNat ∧
        fld s' market a R_CASH = fld s1 market a R_CASH - amount.toNat ∧
        fld s' market a R_BORROWS = fld s1 market a R_BORROWS ∧
        fld s' market a R_RESERVES = fld s1 market a R_RESERVES := by
  obtain ⟨market, pos, _, _, tokenProg, vault, _, userTok, _, a, req, _, amount, _, s1, s2, s3, hTS, hRW, hT⟩ :=
    handleWithdraw_final h
  refine ⟨market, pos, tokenProg, vault, userTok, a, req, amount, s1, s2, s3, ?_⟩
  intro ha hM hP hdisj h8 hspM hML hPL hVM hUM hVP hUP hSp hSpHi hPre
  rcases ha with rfl | rfl
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have pr := fun p hp hp16 hs hd => payout_read hRW hT hPre hSp hSpHi p hp hp16 hs hd
    have eQ := pr (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have eB := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (by omega) (by omega) (by omega) (by omega)
    have eC := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (by omega) (by omega)
    have eR := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega) (by omega) (by omega)
    have eS := pr (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨sh, hsh, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ :=
      takeShares_end_state (Or.inl rfl) hM hP hdisj h8 hspM hTS
    refine ⟨sh, hsh, h1, h2, h3, h4, h5, by rw [eQ]; exact k1, by unfold fld; rw [eS]; exact k2,
      by unfold fld; rw [eC]; exact k3, by unfold fld; rw [eB]; exact k4, by unfold fld; rw [eR]; exact k5⟩
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have pr := fun p hp hp16 hs hd => payout_read hRW hT hPre hSp hSpHi p hp hp16 hs hd
    have eQ := pr (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have eB := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (by omega) (by omega) (by omega) (by omega)
    have eC := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (by omega) (by omega)
    have eR := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega) (by omega) (by omega)
    have eS := pr (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨sh, hsh, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ :=
      takeShares_end_state (Or.inr rfl) hM hP hdisj h8 hspM hTS
    refine ⟨sh, hsh, h1, h2, h3, h4, h5, by rw [eQ]; exact k1, by unfold fld; rw [eS]; exact k2,
      by unfold fld; rw [eC]; exact k3, by unfold fld; rw [eB]; exact k4, by unfold fld; rw [eR]; exact k5⟩

end Loanr.Proofs.WithdrawFinal

#print axioms Loanr.Proofs.WithdrawFinal.handleWithdraw_final
#print axioms Loanr.Proofs.WithdrawFinal.handleWithdraw_final_fields
