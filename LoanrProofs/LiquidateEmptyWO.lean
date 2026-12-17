/-
  loanr proofs, part 28a: the two write-offs of Liquidate's empty-position branch, and the
  token transfer in leaving those fields alone. Split out of LiquidateEmpty to keep memory down.
-/
import LoanrProofs.LiquidateFinal
import LoanrProofs.VaultFrame

namespace Loanr.Proofs.LiquidateEmptyWO
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Program
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidateFinal

set_option maxHeartbeats 4000000 in
/-- LE0a. writeOffDebt on reserve 0 then reserve 1 (what writeOffIfEmpty runs on an empty
    position): both of the position's debts end at 0; for each reserve b, its protocol
    reserve ends at R - min(R, D) and its borrows at B - D, where R, B, D are read before the
    first write-off. Hypotheses: market and position 500+ bytes apart, below the top of memory. -/
theorem writeOffBoth_fields {market pos : AccountView} {s1 u s2 : SvmState}
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hw0 : writeOffDebt market pos 0 s1 = .ok () u) (hw1 : writeOffDebt market pos 1 u = .ok () s2) :
    s2.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) = 0 ∧ s2.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) = 0 ∧
    fld s2 market 0 R_RESERVES = fld s1 market 0 R_RESERVES -
      min (fld s1 market 0 R_RESERVES) (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))).toNat ∧
    fld s2 market 0 R_BORROWS = fld s1 market 0 R_BORROWS - (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))).toNat ∧
    fld s2 market 1 R_RESERVES = fld s1 market 1 R_RESERVES -
      min (fld s1 market 1 R_RESERVES) (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))).toNat ∧
    fld s2 market 1 R_BORROWS = fld s1 market 1 R_BORROWS - (s1.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))).toNat := by
  have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  obtain ⟨r0, b0, -, d0, -⟩ := writeOffDebt_end_state (Or.inl rfl) hM hP hPM hw0
  obtain ⟨r1, b1, -, d1, -⟩ := writeOffDebt_end_state (Or.inr rfl) hM hP hPM hw1
  unfold fld at r0 b0 r1 b1
  have fD0 : s2.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) = u.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) := writeOffDebt_frame hw1 _ (by omega) (by omega) (by omega) (by omega) (apX aW1R aW0D hPM.symm (by decide) (by decide)) (apX aW1B aW0D hPM.symm (by decide) (by decide)) (apS aW1D aW0D (by decide))
  have fR0 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) = u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) := writeOffDebt_frame hw1 _ (by omega) (by omega) (by omega) (by omega) (apS aW1R aW0R (by decide)) (apS aW1B aW0R (by decide)) (apX aW1D aW0R hPM (by decide) (by decide))
  have fB0 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) = u.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) := writeOffDebt_frame hw1 _ (by omega) (by omega) (by omega) (by omega) (apS aW1R aW0B (by decide)) (apS aW1B aW0B (by decide)) (apX aW1D aW0B hPM (by decide) (by decide))
  have gD1 : u.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) = s1.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) := writeOffDebt_frame hw0 _ (by omega) (by omega) (by omega) (by omega) (apX aW0R aW1D hPM.symm (by decide) (by decide)) (apX aW0B aW1D hPM.symm (by decide) (by decide)) (apS aW0D aW1D (by decide))
  have gR1 : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) = s1.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) := writeOffDebt_frame hw0 _ (by omega) (by omega) (by omega) (by omega) (apS aW0R aW1R (by decide)) (apS aW0B aW1R (by decide)) (apX aW0D aW1R hPM (by decide) (by decide))
  have gB1 : u.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) = s1.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) := writeOffDebt_frame hw0 _ (by omega) (by omega) (by omega) (by omega) (apS aW0R aW1B (by decide)) (apS aW0B aW1B (by decide)) (apX aW0D aW1B hPM (by decide) (by decide))
  refine ⟨by rw [fD0]; exact d0, d1,
    by unfold fld; rw [fR0]; exact r0, by unfold fld; rw [fB0]; exact b0,
    by unfold fld; rw [r1, gR1, gD1], by unfold fld; rw [b1, gB1, gD1]⟩

set_option maxHeartbeats 4000000 in
/-- LE0b. A token transfer that changes no 8-byte read more than 253 bytes from its two token
    accounts (signed or unsigned, CpiFrame) leaves both debts of the position and both
    reserves' protocol reserve and borrows unchanged, when the two token accounts sit 500+
    bytes from the market and the position. -/
theorem transfer_keeps {market pos src dst : AccountView} {s2 s' : SvmState}
    (TF2 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ p.toNat) →
      (p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ p.toNat) → s'.readU64 p = s2.readU64 p)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat) :
    s'.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) = s2.readU64 (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) ∧ s'.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) = s2.readU64 (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) ∧
    s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) = s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) ∧ s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) = s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) ∧
    s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) = s2.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) ∧ s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) = s2.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) := by
  have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  exact ⟨TF2 _ (by omega) (by omega) (tokA aW0D h2 (by decide)) (tokA aW0D h5 (by decide)),
    TF2 _ (by omega) (by omega) (tokA aW1D h2 (by decide)) (tokA aW1D h5 (by decide)),
    TF2 _ (by omega) (by omega) (tokA aW0R h1 (by decide)) (tokA aW0R h4 (by decide)),
    TF2 _ (by omega) (by omega) (tokA aW0B h1 (by decide)) (tokA aW0B h4 (by decide)),
    TF2 _ (by omega) (by omega) (tokA aW1R h1 (by decide)) (tokA aW1R h4 (by decide)),
    TF2 _ (by omega) (by omega) (tokA aW1B h1 (by decide)) (tokA aW1B h4 (by decide))⟩

end Loanr.Proofs.LiquidateEmptyWO

#print axioms Loanr.Proofs.LiquidateEmptyWO.writeOffBoth_fields
#print axioms Loanr.Proofs.LiquidateEmptyWO.transfer_keeps
