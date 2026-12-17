/-
  loanr proofs, part 28: Liquidate's empty-position branch on the handler's FINAL state, source level.
-/
import LoanrProofs.LiquidateFinal
import LoanrProofs.VaultFrame
import LoanrProofs.LiquidateEmptyWO

namespace Loanr.Proofs.LiquidateEmpty
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.LiquidateFinal Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidateEmptyWO

set_option maxHeartbeats 8000000 in
/-- LE1. Every successful Liquidate that leaves the position with no shares in either
    reserve (both share fields 0 at s1, after the bookkeeping writes): on the final state
    s', both of the position's debts are 0; for each reserve b, the protocol reserve is
    R - min(R, D) and borrows are B - D, where R, B, D are reserve b's protocol reserve
    and borrows and the position's debt in b at s1 (W1 applied twice and carried through
    the second write-off and the transfer in). At s1 the repaid asset's numbers are
    debt - repayReq, borrows(t) - repayReq and reserve(t). Cash in this branch is VL1.
    Same assumptions as LF1. -/
theorem handleLiquidate_final_empty {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq debt : UInt64) (t s1 s2 : SvmState),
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
      s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 0)) = 0 →
      s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 1)) = 0 →
      s'.readU64 (pos + (ABI.accDataOffset + posDebtOff 0)) = 0 ∧
      s'.readU64 (pos + (ABI.accDataOffset + posDebtOff 1)) = 0 ∧
      fld s' market 0 R_RESERVES = fld s1 market 0 R_RESERVES -
        min (fld s1 market 0 R_RESERVES) (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff 0))).toNat ∧
      fld s' market 0 R_BORROWS = fld s1 market 0 R_BORROWS -
        (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff 0))).toNat ∧
      fld s' market 1 R_RESERVES = fld s1 market 1 R_RESERVES -
        min (fld s1 market 1 R_RESERVES) (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff 1))).toNat ∧
      fld s' market 1 R_BORROWS = fld s1 market 1 R_BORROWS -
        (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff 1))).toNat ∧
      s1.readU64 (pos + (ABI.accDataOffset + posDebtOff da)) = debt - repayReq ∧
      fld s1 market da R_BORROWS = fld t market da R_BORROWS - repayReq.toNat ∧
      fld s1 market da R_RESERVES = fld t market da R_RESERVES := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, n1, n2, hs, hW,
    tokenProg, liqDTok, dMint, dVault, liq, hT⟩ := handleLiquidate_end_state h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, t, s1, s2, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hz0 hz1
  obtain ⟨e0D, e1D, e0R, e0B, e1R, e1B⟩ := transfer_keeps (transfer_in_facts hPre hT).2 hM hP hML hPL h1 h2 h4 h5
  rcases writeOffIfEmpty_cases hW with ⟨hne, -⟩ | ⟨-, -, u, hw0, hw1⟩
  · exact absurd ⟨hz0, hz1⟩ hne
  obtain ⟨d0, d1, r0, b0, r1, b1⟩ := writeOffBoth_fields hM hP hPM hw0 hw1
  refine ⟨by rw [e0D]; exact d0, by rw [e1D]; exact d1,
    by unfold fld at r0 ⊢; rw [e0R]; exact r0, by unfold fld at b0 ⊢; rw [e0B]; exact b0,
    by unfold fld at r1 ⊢; rw [e1R]; exact r1, by unfold fld at b1 ⊢; rw [e1B]; exact b1, ?_⟩
  clear e0D e1D e0R e0B e1R e1B d0 d1 r0 b0 r1 b1 hw0 hw1 hPre hT hW h1 h2 h3 h4 h5 h6 hz0 hz1
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    exact ⟨k1, by unfold fld; exact k2, by unfold fld; rw [k6]⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    exact ⟨k1, by unfold fld; exact k2, by unfold fld; rw [k6]⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    exact ⟨k1, by unfold fld; exact k2, by unfold fld; rw [k6]⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    exact ⟨k1, by unfold fld; exact k2, by unfold fld; rw [k6]⟩

end Loanr.Proofs.LiquidateEmpty

#print axioms Loanr.Proofs.LiquidateEmpty.handleLiquidate_final_empty
