/-
  loanr proofs, part 30: Deposit as one share-ledger step, source level.
  D4 ties the share total Deposit adds to (total) to the stored total-shares field, read at
  the state m where the handler reads it, and shows nothing between that read and the token
  transfer changes memory at or above the stack pointer. D5 then gives the whole share
  effect of a Deposit from m to the final state: the reserve's stored total and the
  position's stored shares both grow by exactly the same minted shares.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.Deposit
import LoanrProofs.SolvencySource
import LoanrProofs.VaultFrame

namespace Loanr.Proofs.ShareDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost

set_option maxHeartbeats 4000000 in
/-- D4 (source level, linked to the stored total). As D3 (handleDeposit_linked), plus: the
    total Deposit adds to is the stored total-shares field read at state m, and every 8-byte
    read at or above m's stack pointer is the same at s0 (the transfer's start) as at m. -/
theorem handleDeposit_share_link {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount total shares : UInt64)
      (m s0 t : SvmState),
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
  iterate 20 (first | (have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn) | (dsimp only at h))
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, m, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨tot, m1, hrd, h⟩ := hn
  unfold rd AccountView.readDataU64 at hrd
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
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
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
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htot, fun _ _ _ _ => rfl, hT, n1, n2, n3, rfl⟩
  · obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨sh, m4, hmd, h⟩ := hn
    have hn := SvmPeel.bind_require_ok h; clear h; obtain ⟨-, h⟩ := hn
    have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, t, hT, h⟩ := hn
    try dsimp only at h
    unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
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
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htot,
      fun hsp p hp hp16 => (mulDivDown_fr hsp hmd).1.2.2 p hp hp16, hT, n1, n2, n3, rfl⟩

set_option maxHeartbeats 4000000 in
/-- D5 (source level, whole share effect). Every successful Deposit, from the state m where
    it reads the reserve's total shares to the final state s': the stored total shares and
    the position's stored shares both grow by exactly the same number of minted shares.
    This is the ledger step "deposit" of SharesSum on the program's own states. Hypotheses:
    asset 0 or 1; market and position in account memory, 500+ bytes apart and 500 bytes
    below the top of memory; the user's token account and the vault 500+ bytes from both;
    the transfer preconditions at s0 (TransferInPre); at m, 8 bytes of stack room and the
    stack pointer at or below the market and the position (stack below account memory). -/
theorem handleDeposit_share_step {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (shares : UInt64)
      (m s0 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      8 ≤ m.stackSp.toNat → m.stackSp.toNat ≤ market.toNat → m.stackSp.toNat ≤ pos.toNat →
      fld s' market a R_SHARES = fld m market a R_SHARES + shares.toNat ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
        (m.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat + shares.toNat := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t,
    htot, hfr, hT, n1, n2, n3, hs⟩ := handleDeposit_share_link h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, shares, m, s0, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hUP hPre hsp8 hspM hspP
  have TF2 := (transfer_in_facts hPre hT).2
  rcases ha with rfl | rfl
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨-, k2, k3⟩ := core
    rw [← hs] at k2 k3
    have eQ := TF2 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have fQ := hfr hsp8 (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · unfold fld; rw [k2, htot]
    · rw [k3, eQ, fQ]
  · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨-, k2, k3⟩ := core
    rw [← hs] at k2 k3
    have eQ := TF2 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega) (by omega) (by omega)
    have fQ := hfr hsp8 (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · unfold fld; rw [k2, htot]
    · rw [k3, eQ, fQ]

end Loanr.Proofs.ShareDeposit

#print axioms Loanr.Proofs.ShareDeposit.handleDeposit_share_link
#print axioms Loanr.Proofs.ShareDeposit.handleDeposit_share_step
