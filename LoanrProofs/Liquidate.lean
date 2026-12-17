/-
  loanr proofs, part 12: the program's Liquidate handler end state, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Liquidate
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

set_option maxHeartbeats 8000000 in
/-- L1 (source level, exact). Every successful Liquidate, from the state t after its
    price and share math: exactly five writes give s1. Debt side (asset da): the
    position's debt := debt - repayReq, borrows := satSub(borrows, repayReq),
    cash := cash + repayReq (no overflow). Collateral side (asset ca): the position's
    shares := held - shares and the liquidator's shares := liquidator's shares + shares
    (no overflow), with shares = min(sharesWanted, held). Then writeOffIfEmpty runs on
    s1, and the last step is the token transfer of repayReq from the liquidator into
    the vault. The reserve's total shares are not written. -/
theorem handleLiquidate_end_state {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos : AccountView) (da ca : UInt8) (repayReq debt held sw : UInt64)
      (t s1 s2 : SvmState),
      let shares := if sw ≤ held then sw else held
      let D := pos + (ABI.accDataOffset + posDebtOff da)
      let B := market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff da + R_CASH))
      let Q := pos + (ABI.accDataOffset + posSharesOff ca)
      let L := liqPos + (ABI.accDataOffset + posSharesOff ca)
      let t1 := t.writeU64 D (debt - repayReq)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) repayReq)
      let t3 := t2.writeU64 C (t2.readU64 C + repayReq)
      let t4 := t3.writeU64 Q (held - shares)
      (t2.readU64 C).toNat + repayReq.toNat < 2 ^ 64 ∧
      (t4.readU64 L).toNat + shares.toNat < 2 ^ 64 ∧
      s1 = t4.writeU64 L (t4.readU64 L + shares) ∧
      writeOffIfEmpty market pos s1 = .ok () s2 ∧
      ∃ (tokenProg liqDTok dMint dVault liq : AccountView),
        tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s' := by
  unfold handleLiquidate at h
  iterate 32 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h requireLiquidatable
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨p0, p1⟩, _, -, h⟩ := hn
  try dsimp only at h
  iterate 12 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h wr
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨⟨⟩, s2, hW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, s2, n1, n2, rfl, hW, _, _, _, _, _, h⟩

/-- Core: the five bookkeeping writes of Liquidate, read back. -/
theorem liq_core (t : SvmState) (dA bA cA rA sA qA lA : UInt64) (M P Lq c c' e f : Nat)
    (debt repay held sh : UInt64)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hL : Lq + 400 < 2 ^ 64)
    (hc : c + 24 ≤ 400) (hc' : c' + 32 ≤ 400) (he : e + 8 ≤ 400) (hf : f + 8 ≤ 400) (hef : f + 8 ≤ e)
    (hcc : c = c' ∨ c + 48 ≤ c' ∨ c' + 48 ≤ c)
    (hPM : P + 400 ≤ M ∨ M + 400 ≤ P) (hLM : Lq + 400 ≤ M ∨ M + 400 ≤ Lq) (hLP : Lq + 400 ≤ P ∨ P + 400 ≤ Lq)
    (hdA : dA.toNat = P + e) (hbA : bA.toNat = M + c + 8) (hcA : cA.toNat = M + c)
    (hrA : rA.toNat = M + c + 16) (hsA : sA.toNat = M + c' + 24)
    (hqA : qA.toNat = P + f) (hlA : lA.toNat = Lq + f) :
    let t1 := t.writeU64 dA (debt - repay)
    let t2 := t1.writeU64 bA (satSub (t1.readU64 bA) repay)
    let t3 := t2.writeU64 cA (t2.readU64 cA + repay)
    let t4 := t3.writeU64 qA (held - sh)
    (t2.readU64 cA).toNat + repay.toNat < 2 ^ 64 →
    (t4.readU64 lA).toNat + sh.toNat < 2 ^ 64 →
    let s1 := t4.writeU64 lA (t4.readU64 lA + sh)
    s1.readU64 dA = debt - repay ∧
    (s1.readU64 bA).toNat = (t.readU64 bA).toNat - repay.toNat ∧
    (s1.readU64 cA).toNat = (t.readU64 cA).toNat + repay.toNat ∧
    s1.readU64 qA = held - sh ∧
    (s1.readU64 lA).toNat = (t.readU64 lA).toNat + sh.toNat ∧
    s1.readU64 rA = t.readU64 rA ∧
    s1.readU64 sA = t.readU64 sA := by
  intro t1 t2 t3 t4 n1 n2 s1
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (u : SvmState) w, (u.writeU64 p w).readU64 q = u.readU64 q :=
    fun p q hp hq hd u w => rd_wr_ne u p q w hp hq hd
  have eB : t1.readU64 bA = t.readU64 bA := nd dA bA (by omega) (by omega) (by omega) t _
  have eC : t2.readU64 cA = t.readU64 cA := by
    show (t1.writeU64 bA _).readU64 cA = _
    rw [nd bA cA (by omega) (by omega) (by omega), nd dA cA (by omega) (by omega) (by omega)]
  have eL : t4.readU64 lA = t.readU64 lA := by
    show (t3.writeU64 qA _).readU64 lA = _
    rw [nd qA lA (by omega) (by omega) (by omega)]
    show (t2.writeU64 cA _).readU64 lA = _
    rw [nd cA lA (by omega) (by omega) (by omega)]
    show (t1.writeU64 bA _).readU64 lA = _
    rw [nd bA lA (by omega) (by omega) (by omega), nd dA lA (by omega) (by omega) (by omega)]
  -- reading any address the last k writes miss
  have r4 : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
      (lA.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ lA.toNat) → s1.readU64 q = t4.readU64 q :=
    fun q hq hd => nd lA q (by omega) hq hd t4 _
  have r3 : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
      (qA.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ qA.toNat) → t4.readU64 q = t3.readU64 q :=
    fun q hq hd => nd qA q (by omega) hq hd t3 _
  have r2 : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
      (cA.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ cA.toNat) → t3.readU64 q = t2.readU64 q :=
    fun q hq hd => nd cA q (by omega) hq hd t2 _
  have r1 : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
      (bA.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ bA.toNat) → t2.readU64 q = t1.readU64 q :=
    fun q hq hd => nd bA q (by omega) hq hd t1 _
  have r0 : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 →
      (dA.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ dA.toNat) → t1.readU64 q = t.readU64 q :=
    fun q hq hd => nd dA q (by omega) hq hd t _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r4 dA (by omega) (by omega), r3 dA (by omega) (by omega), r2 dA (by omega) (by omega),
      r1 dA (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · rw [r4 bA (by omega) (by omega), r3 bA (by omega) (by omega), r2 bA (by omega) (by omega)]
    show ((t1.writeU64 bA _).readU64 bA).toNat = _
    rw [readU64_writeU64_same', eB, satSub_toNat]
  · rw [r4 cA (by omega) (by omega), r3 cA (by omega) (by omega)]
    show ((t2.writeU64 cA _).readU64 cA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap n1, eC]
  · rw [r4 qA (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · show ((t4.writeU64 lA _).readU64 lA).toNat = _
    rw [readU64_writeU64_same', u64_add_toNat_noWrap n2, eL]
  · rw [r4 rA (by omega) (by omega), r3 rA (by omega) (by omega), r2 rA (by omega) (by omega),
      r1 rA (by omega) (by omega), r0 rA (by omega) (by omega)]
  · rw [r4 sA (by omega) (by omega), r3 sA (by omega) (by omega), r2 sA (by omega) (by omega),
      r1 sA (by omega) (by omega), r0 sA (by omega) (by omega)]

set_option maxHeartbeats 8000000 in
/-- L2 (source level). Every successful Liquidate, read back on s1 (after its five
    bookkeeping writes, before writeOffIfEmpty and the transfer in), relative to the
    state t before them: debt side (asset da) debt := debt - repayReq, borrows drop by
    repayReq, cash grows by repayReq, the protocol reserve is unchanged, so supplier
    assets of reserve da do not go down; collateral side (asset ca) the position keeps
    held - shares (held = its shares as the handler read them), the liquidator's
    shares grow by exactly shares, and the reserve's total shares are unchanged.
    Layout hypotheses: both assets 0 or 1, and market, position and liquidator position
    pairwise 500+ bytes apart below the top of memory. -/
theorem handleLiquidate_fields {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos : AccountView) (da ca : UInt8) (repayReq debt held sw : UInt64) (t s1 : SvmState),
      (∃ s2, writeOffIfEmpty market pos s1 = .ok () s2) ∧
      ((da = 0 ∨ da = 1) → (ca = 0 ∨ ca = 1) →
       market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 → liqPos.toNat + 500 < 2 ^ 64 →
       (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
       (liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat) →
       (liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat) →
       let shares := if sw ≤ held then sw else held
       s1.readU64 (pos + (ABI.accDataOffset + posDebtOff da)) = debt - repayReq ∧
       fld s1 market da R_BORROWS = fld t market da R_BORROWS - repayReq.toNat ∧
       fld s1 market da R_CASH = fld t market da R_CASH + repayReq.toNat ∧
       s1.readU64 (pos + (ABI.accDataOffset + posSharesOff ca)) = held - shares ∧
       (s1.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat =
         (t.readU64 (liqPos + (ABI.accDataOffset + posSharesOff ca))).toNat + shares.toNat ∧
       fld s1 market da R_RESERVES = fld t market da R_RESERVES ∧
       fld s1 market ca R_SHARES = fld t market ca R_SHARES ∧
       assets (fld t market da R_CASH) (fld t market da R_BORROWS) (fld t market da R_RESERVES) ≤
         assets (fld s1 market da R_CASH) (fld s1 market da R_BORROWS) (fld s1 market da R_RESERVES)) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, n1, n2, hs, hW, -⟩ :=
    handleLiquidate_end_state h
  refine ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, ⟨s2, hW⟩, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP shares
  subst hs
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have core := liq_core t
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 176 (by decide) (by omega)])
        (by rw [addr_eq _ _ 216 (by decide) (by omega)])
        (by rw [addr_eq _ _ 208 (by decide) (by omega)])
        (by rw [addr_eq _ _ 224 (by decide) (by omega)])
        (by rw [addr_eq _ _ 232 (by decide) (by omega)])
        (by rw [addr_eq _ _ 160 (by decide) (by omega)])
        (by rw [addr_eq _ _ 160 (by decide) (by omega)]) n1 n2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], k4, k5, by unfold fld; rw [k6],
      by unfold fld; rw [k7], ?_⟩
    unfold fld
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have core := liq_core t
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 176 (by decide) (by omega)])
        (by rw [addr_eq _ _ 216 (by decide) (by omega)])
        (by rw [addr_eq _ _ 208 (by decide) (by omega)])
        (by rw [addr_eq _ _ 224 (by decide) (by omega)])
        (by rw [addr_eq _ _ 280 (by decide) (by omega)])
        (by rw [addr_eq _ _ 168 (by decide) (by omega)])
        (by rw [addr_eq _ _ 168 (by decide) (by omega)]) n1 n2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], k4, k5, by unfold fld; rw [k6],
      by unfold fld; rw [k7], ?_⟩
    unfold fld
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have core := liq_core t
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 192 (by decide) (by omega)])
        (by rw [addr_eq _ _ 264 (by decide) (by omega)])
        (by rw [addr_eq _ _ 256 (by decide) (by omega)])
        (by rw [addr_eq _ _ 272 (by decide) (by omega)])
        (by rw [addr_eq _ _ 232 (by decide) (by omega)])
        (by rw [addr_eq _ _ 160 (by decide) (by omega)])
        (by rw [addr_eq _ _ 160 (by decide) (by omega)]) n1 n2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], k4, k5, by unfold fld; rw [k6],
      by unfold fld; rw [k7], ?_⟩
    unfold fld
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _
  · have core := liq_core t
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [addr_eq _ _ 192 (by decide) (by omega)])
        (by rw [addr_eq _ _ 264 (by decide) (by omega)])
        (by rw [addr_eq _ _ 256 (by decide) (by omega)])
        (by rw [addr_eq _ _ 272 (by decide) (by omega)])
        (by rw [addr_eq _ _ 280 (by decide) (by omega)])
        (by rw [addr_eq _ _ 168 (by decide) (by omega)])
        (by rw [addr_eq _ _ 168 (by decide) (by omega)]) n1 n2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := core
    refine ⟨k1, by unfold fld; rw [k2], by unfold fld; rw [k3], k4, k5, by unfold fld; rw [k6],
      by unfold fld; rw [k7], ?_⟩
    unfold fld
    rw [k2, k3, k6]
    exact repay_assets_nondecreasing _ _ _ _

end Loanr.Proofs.Liquidate

#print axioms Loanr.Proofs.Liquidate.handleLiquidate_end_state
#print axioms Loanr.Proofs.Liquidate.handleLiquidate_fields
