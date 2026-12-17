/-
  loanr proofs, part 11: the program's withdraw step (takeShares) end state and the
  Withdraw handler, source level.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff

namespace Loanr.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff

/-- sharesToAmount changes nothing, or (128-bit path of mulDivDown) only writes the
    8 stack bytes just below the stack pointer. -/
theorem sharesToAmount_frame {market : AccountView} {a : UInt8} {shares amt : UInt64} {s s1 : SvmState}
    (h : sharesToAmount market a shares s = .ok amt s1) :
    s1 = s ∨ s1 = { s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) amt := by
  unfold sharesToAmount rd at h
  svm_peel_all h
  split at h
  · exact Or.inl ((pure_ok_iff _ _ _ _).mp h).2
  · obtain ⟨assets, _, h⟩ := bind_pureM_ok h
    unfold mulDivDown at h
    exact LeanSVM.Verify.MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h

/-- A read at or above the stack pointer is unchanged by such a step. -/
theorem frame_read {s s1 : SvmState} {v : UInt64}
    (hfr : s1 = s ∨ s1 = { s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) v)
    (hsp8 : 8 ≤ s.stackSp.toNat)
    (p : UInt64) (hp : s.stackSp.toNat ≤ p.toNat) (hp16 : p.toNat + 16 ≤ 2 ^ 64) :
    s1.readU64 p = s.readU64 p := by
  rcases hfr with rfl | rfl
  · rfl
  · have e8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      u64_sub_toNat_noWrap (by show (8:UInt64).toNat ≤ _; exact hsp8)
    have hlt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
    rw [rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    rfl

/-- Core: the three writes at the end of takeShares, read back. -/
theorem withdraw_core (t : SvmState) (cA bA rA sA qA : UInt64) (M P c e : Nat) (held sh amt : UInt64)
    (hM : M + 400 < 2 ^ 64) (hP : P + 400 < 2 ^ 64) (hc : c + 32 ≤ 400) (he : e + 8 ≤ 400)
    (hdisj : P + 400 ≤ M ∨ M + 400 ≤ P)
    (hcA : cA.toNat = M + c) (hbA : bA.toNat = M + c + 8) (hrA : rA.toNat = M + c + 16)
    (hsA : sA.toNat = M + c + 24) (hqA : qA.toNat = P + e)
    (hamt : amt ≤ t.readU64 cA)
    (hsh : sh.toNat ≤ ((t.writeU64 qA (held - sh)).readU64 sA).toNat) :
    let t1 := t.writeU64 qA (held - sh)
    let t2 := t1.writeU64 sA (t1.readU64 sA - sh)
    let s' := t2.writeU64 cA (t.readU64 cA - amt)
    s'.readU64 qA = held - sh ∧
    (s'.readU64 sA).toNat = (t.readU64 sA).toNat - sh.toNat ∧
    (s'.readU64 cA).toNat = (t.readU64 cA).toNat - amt.toNat ∧
    s'.readU64 bA = t.readU64 bA ∧
    s'.readU64 rA = t.readU64 rA := by
  intro t1 t2 s'
  have nd : ∀ p q : UInt64, p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → ∀ (u : SvmState) w, (u.writeU64 p w).readU64 q = u.readU64 q :=
    fun p q hp hq hd u w => rd_wr_ne u p q w hp hq hd
  have e1 : t1.readU64 sA = t.readU64 sA := nd qA sA (by omega) (by omega) (by omega) t _
  rw [e1] at hsh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (t2.writeU64 cA _).readU64 qA = _
    rw [nd cA qA (by omega) (by omega) (by omega)]
    show (t1.writeU64 sA _).readU64 qA = _
    rw [nd sA qA (by omega) (by omega) (by omega), readU64_writeU64_same']
  · show ((t2.writeU64 cA _).readU64 sA).toNat = _
    rw [nd cA sA (by omega) (by omega) (by omega)]
    show ((t1.writeU64 sA _).readU64 sA).toNat = _
    rw [readU64_writeU64_same', e1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsh)]
  · show ((t2.writeU64 cA _).readU64 cA).toNat = _
    rw [readU64_writeU64_same', UInt64.toNat_sub_of_le _ _ hamt]
  · show (t2.writeU64 cA _).readU64 bA = _
    rw [nd cA bA (by omega) (by omega) (by omega)]
    show (t1.writeU64 sA _).readU64 bA = _
    rw [nd sA bA (by omega) (by omega) (by omega), nd qA bA (by omega) (by omega) (by omega)]
  · show (t2.writeU64 cA _).readU64 rA = _
    rw [nd cA rA (by omega) (by omega) (by omega)]
    show (t1.writeU64 sA _).readU64 rA = _
    rw [nd sA rA (by omega) (by omega) (by omega), nd qA rA (by omega) (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
/-- WD1 (source level). End state of the program's takeShares (the withdraw step) for
    asset a, against its own input state s: with held = the position's shares and
    shares = (all of them if req = u64 max, else req), 0 < shares <= held,
    0 < amount <= cash, and afterwards the position holds held - shares, the reserve's
    total shares drop by exactly shares (no underflow), cash drops by exactly amount,
    borrows and the protocol reserve are unchanged. Hypotheses: layout as in W1, and
    the stack pointer is at least 8 and at or below the market address (the SBF
    memory map puts the stack below the input accounts). -/
theorem takeShares_end_state {market pos : AccountView} {a : UInt8} {req amount : UInt64} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hdisj : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp8 : 8 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h : takeShares market pos a req s = .ok amount s') :
    ∃ shares : UInt64,
      shares = (if (req == ALL) = true then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) ∧
      0 < shares.toNat ∧
      shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
      0 < amount.toNat ∧ amount.toNat ≤ fld s market a R_CASH ∧
      shares.toNat ≤ fld s market a R_SHARES ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
        (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
      fld s' market a R_SHARES = fld s market a R_SHARES - shares.toNat ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      fld s' market a R_BORROWS = fld s market a R_BORROWS ∧
      fld s' market a R_RESERVES = fld s market a R_RESERVES := by
  unfold takeShares rd wr at h
  svm_peel_all h
  obtain ⟨amt, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold AccountView.readDataU64 AccountView.writeDataU64 at h
  svm_peel_all h
  rename_i hShares hPos hCash
  obtain ⟨hra, hs'⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hra hs'
  have hfr := sharesToAmount_frame h1
  have eShares : (if (req == ALL) = true then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req)
      = (if req = ALL then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) := by
    simp only [beq_iff_eq]
  have hPos' : 0 < (if (req == ALL) = true then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req).toNat := by
    rw [eShares]; exact UInt64.lt_iff_toNat_lt.mp hShares.1
  have hLe' : (if (req == ALL) = true then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req).toNat ≤
      (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat := by
    rw [eShares]; exact UInt64.le_iff_toNat_le.mp hShares.2
  replace hShares : 0 < _ ∧ _ ≤ _ := And.intro hPos' (UInt64.le_iff_toNat_le.mpr hLe')
  have hAmt' : 0 < amount.toNat := UInt64.lt_iff_toNat_lt.mp hPos
  clear hPos eShares h1
  generalize (if (req == ALL) = true then s.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) = sh
    at hShares hPos' hLe' hg hfr ⊢
  rcases ha with rfl | rfl
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have fC := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
    have fB := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (by omega) (by omega)
    have fR := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (by omega) (by omega)
    have fS := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (by omega) (by omega)
    rw [fC] at hCash
    have core := withdraw_core s1
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 72
        (s.readU64 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8)))) sh amount
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [fC]; exact hCash) hg
    have hgS : sh.toNat ≤ (s.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)))).toNat := by
      have hg' := hg
      rw [rd_wr_ne s1 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) _ (by omega) (by omega) (by omega), fS] at hg'
      exact hg'
    obtain ⟨k1, k2, k3, k4, k5⟩ := core
    rw [fS] at k2
    rw [fB] at k4
    rw [fR] at k5
    refine ⟨sh, rfl, hPos', hLe', hAmt', UInt64.le_iff_toNat_le.mp hCash, hgS, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k1, UInt64.toNat_sub_of_le _ _ hShares.2]
    · unfold fld; rw [k2]
    · unfold fld; rw [k3, fC]
    · unfold fld; rw [k4]
    · unfold fld; rw [k5]
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have fC := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
    have fB := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (by omega) (by omega)
    have fR := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (by omega) (by omega)
    have fS := frame_read hfr hsp8 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (by omega) (by omega)
    rw [fC] at hCash
    have core := withdraw_core s1
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)))
        (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 80
        (s.readU64 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8)))) sh amount
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [fC]; exact hCash) hg
    have hgS : sh.toNat ≤ (s.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)))).toNat := by
      have hg' := hg
      rw [rd_wr_ne s1 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) _ (by omega) (by omega) (by omega), fS] at hg'
      exact hg'
    obtain ⟨k1, k2, k3, k4, k5⟩ := core
    rw [fS] at k2
    rw [fB] at k4
    rw [fR] at k5
    refine ⟨sh, rfl, hPos', hLe', hAmt', UInt64.le_iff_toNat_le.mp hCash, hgS, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k1, UInt64.toNat_sub_of_le _ _ hShares.2]
    · unfold fld; rw [k2]
    · unfold fld; rw [k3, fC]
    · unfold fld; rw [k4]
    · unfold fld; rw [k5]

set_option maxHeartbeats 4000000 in
/-- WD2 (source level). Every successful Withdraw: takeShares ran on some state s1 and
    returned amount (state s2), the borrow-limit gate then passed on exactly s2, and the
    last step is the signed transfer of exactly amount out of the vault. Given the layout
    and stack hypotheses of WD1 on s1, s2's fields are WD1's end state: the position and
    the reserve's total shares both drop by the same shares, cash drops by amount,
    borrows and the protocol reserve are unchanged. Not covered: that the gate and the
    transfer leave these fields alone. -/
theorem handleWithdraw_end_state {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (req now amount : UInt64)
      (bump : UInt8) (s1 s2 s3 s4 : SvmState),
      takeShares market pos a req s1 = .ok amount s2 ∧
      requireWithinBorrowLimit market pos pS pU now s2 = .ok () s3 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s4 = .ok () s' ∧
      ((a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
       (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
       8 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ market.toNat →
       ∃ shares : UInt64,
        shares = (if (req == ALL) = true then s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a)) else req) ∧
        0 < shares.toNat ∧
        shares.toNat ≤ (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
        0 < amount.toNat ∧ amount.toNat ≤ fld s1 market a R_CASH ∧
        shares.toNat ≤ fld s1 market a R_SHARES ∧
        (s2.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
        fld s2 market a R_SHARES = fld s1 market a R_SHARES - shares.toNat ∧
        fld s2 market a R_CASH = fld s1 market a R_CASH - amount.toNat ∧
        fld s2 market a R_BORROWS = fld s1 market a R_BORROWS ∧
        fld s2 market a R_RESERVES = fld s1 market a R_RESERVES) := by
  unfold handleWithdraw at h
  iterate 26 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  bind_head_is h takeShares
  obtain ⟨_, _, hT, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  bind_head_is h requireWithinBorrowLimit
  obtain ⟨⟨⟩, _, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, _, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, hRW, h,
    fun ha hM hP hd h8 hsp => takeShares_end_state ha hM hP hd h8 hsp hT⟩

end Loanr.Proofs.Withdraw

#print axioms Loanr.Proofs.Withdraw.takeShares_end_state
#print axioms Loanr.Proofs.Withdraw.handleWithdraw_end_state
