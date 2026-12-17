/-
  loanr proofs, part 20: Liquidate end state on the handler's FINAL state, source level.
-/
import LoanrProofs.Liquidate
import LoanrProofs.WriteOffFrame
import LoanrProofs.LiquidatePost

namespace Loanr.Proofs.LiquidateFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost

theorem apX {p q : UInt64} {A B i j : Nat} (hp : p.toNat = A + i) (hq : q.toNat = B + j)
    (hAB : A + 500 ≤ B ∨ B + 500 ≤ A) (hi : i ≤ 400) (hj : j ≤ 400) : Apart p q := by
  unfold Apart; omega

theorem apS {p q : UInt64} {A i j : Nat} (hp : p.toNat = A + i) (hq : q.toNat = A + j)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) : Apart p q := by
  unfold Apart; omega

theorem tokA {q tok : UInt64} {B j : Nat} (hq : q.toNat = B + j)
    (h : tok.toNat + 500 ≤ B ∨ B + 500 ≤ tok.toNat) (hj : j ≤ 400) :
    q.toNat + 8 ≤ tok.toNat ∨ tok.toNat + 253 ≤ q.toNat := by
  omega

set_option maxHeartbeats 8000000 in
/-- L3 (source level, FINAL state). Every successful Liquidate, read on the handler's final
    state s' against the state t before its bookkeeping writes. Always: the position keeps
    held - shares of collateral asset ca, the liquidator's position gains exactly shares,
    and the reserve's total shares of ca are unchanged (write-off and the transfer in are
    proven not to touch them). If after the writes the position still holds shares in
    some reserve (so writeOffIfEmpty does nothing): debt := debt - repayReq, borrows of da
    drop by repayReq, cash of da grows by repayReq, the protocol reserve is unchanged and
    supplier assets of da do not go down, all on s'. (If the position is left empty, its
    debts are written off instead; see W1.) Hypotheses: layout as in L2, the three program
    accounts in account memory and 500+ bytes from the liquidator's token account and the
    vault, and lean-svm's SPL Token CPI preconditions at the transfer (TransferInPre). -/
theorem handleLiquidate_final_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq debt held sw : UInt64) (t s1 s2 : SvmState),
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
      let shares := if sw ≤ held then sw else held
      s'.readU64 (pos + (ABI.accDataOffset + posSharesOff ca)) = held - shares ∧
      (s'.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
        (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
      fld s' market ca R_SHARES = fld t market ca R_SHARES ∧
      (¬ (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 0)) = 0 ∧
          s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 1)) = 0) →
        s'.readU64 (pos + (ABI.accDataOffset + posDebtOff da)) = debt - repayReq ∧
        fld s' market da R_BORROWS = fld t market da R_BORROWS - repayReq.toNat ∧
        fld s' market da R_CASH = fld t market da R_CASH + repayReq.toNat ∧
        fld s' market da R_RESERVES = fld t market da R_RESERVES ∧
        assets (fld t market da R_CASH) (fld t market da R_BORROWS) (fld t market da R_RESERVES) ≤
          assets (fld s' market da R_CASH) (fld s' market da R_BORROWS) (fld s' market da R_RESERVES)) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, n1, n2, hs, hW,
    tokenProg, liqDTok, dMint, dVault, liq, hT⟩ := handleLiquidate_end_state h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, held, sw,
    t, s1, s2, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre shares
  have post := fun q hq hq16 hs hd hw => liq_post_read hM hP hW hPre hT q hq hq16 hs hd hw
  clear hW hT hPre
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7], fun hne => ?_⟩
    have eD := post (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (by omega) (by omega) (tokA aD h2 (by decide)) (tokA aD h5 (by decide)) (Or.inl hne)
    have eB := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (by omega) (by omega) (tokA aB h1 (by decide)) (tokA aB h4 (by decide)) (Or.inl hne)
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide)) (Or.inl hne)
    have eR := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega) (tokA aR h1 (by decide)) (tokA aR h4 (by decide)) (Or.inl hne)
    unfold fld
    rw [eD, eB, eC, eR]
    refine ⟨k1, k2, k3, by rw [k6], ?_⟩
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7], fun hne => ?_⟩
    have eD := post (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (by omega) (by omega) (tokA aD h2 (by decide)) (tokA aD h5 (by decide)) (Or.inl hne)
    have eB := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (by omega) (by omega) (tokA aB h1 (by decide)) (tokA aB h4 (by decide)) (Or.inl hne)
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide)) (Or.inl hne)
    have eR := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega) (tokA aR h1 (by decide)) (tokA aR h4 (by decide)) (Or.inl hne)
    unfold fld
    rw [eD, eB, eC, eR]
    refine ⟨k1, k2, k3, by rw [k6], ?_⟩
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7], fun hne => ?_⟩
    have eD := post (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (by omega) (by omega) (tokA aD h2 (by decide)) (tokA aD h5 (by decide)) (Or.inl hne)
    have eB := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (by omega) (by omega) (tokA aB h1 (by decide)) (tokA aB h4 (by decide)) (Or.inl hne)
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide)) (Or.inl hne)
    have eR := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega) (tokA aR h1 (by decide)) (tokA aR h4 (by decide)) (Or.inl hne)
    unfold fld
    rw [eD, eB, eC, eR]
    refine ⟨k1, k2, k3, by rw [k6], ?_⟩
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    rw [← hs] at core
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨by rw [post (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aQ h2 (by decide)) (tokA aQ h5 (by decide)) (Or.inr ⟨apX aW0R aQ hPM.symm (by decide) (by decide),
          apX aW0B aQ hPM.symm (by decide) (by decide),
          apS aW0D aQ (by decide),
          apX aW1R aQ hPM.symm (by decide) (by decide),
          apX aW1B aQ hPM.symm (by decide) (by decide),
          apS aW1D aQ (by decide)⟩)]; exact k4,
      by rw [post (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (tokA aL h3 (by decide)) (tokA aL h6 (by decide)) (Or.inr ⟨apX aW0R aL hLM.symm (by decide) (by decide),
          apX aW0B aL hLM.symm (by decide) (by decide),
          apX aW0D aL hLP.symm (by decide) (by decide),
          apX aW1R aL hLM.symm (by decide) (by decide),
          apX aW1B aL hLM.symm (by decide) (by decide),
          apX aW1D aL hLP.symm (by decide) (by decide)⟩)]; exact k5,
      by unfold fld; rw [post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega) (tokA aS h1 (by decide)) (tokA aS h4 (by decide)) (Or.inr ⟨apS aW0R aS (by decide),
          apS aW0B aS (by decide),
          apX aW0D aS hPM (by decide) (by decide),
          apS aW1R aS (by decide),
          apS aW1B aS (by decide),
          apX aW1D aS hPM (by decide) (by decide)⟩), k7], fun hne => ?_⟩
    have eD := post (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (by omega) (by omega) (tokA aD h2 (by decide)) (tokA aD h5 (by decide)) (Or.inl hne)
    have eB := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (by omega) (by omega) (tokA aB h1 (by decide)) (tokA aB h4 (by decide)) (Or.inl hne)
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide)) (Or.inl hne)
    have eR := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega) (tokA aR h1 (by decide)) (tokA aR h4 (by decide)) (Or.inl hne)
    unfold fld
    rw [eD, eB, eC, eR]
    refine ⟨k1, k2, k3, by rw [k6], ?_⟩
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _

end Loanr.Proofs.LiquidateFinal

#print axioms Loanr.Proofs.LiquidateFinal.handleLiquidate_final_fields
