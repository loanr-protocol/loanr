/-
  loanr proofs, part 41: InitMarket leaves both reserves' tracked cash and total shares at 0.
-/
import LoanrProofs.HandlerTac
import LoanrProofs.WriteOff
import LoanrProofs.WriteOffFrame

namespace Loanr.Proofs.InitCash
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame

/-- An 8-byte read not overlapping a 1-byte write is unchanged. -/
theorem rd_wr8_ne (s : SvmState) (p q : UInt64) (v : UInt8) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU8 p v).readU64 q = s.readU64 q := by
  apply readU64_eq_of_memEqRange hq
  intro x hx
  apply mem_writeU8_outside
  unfold inSpan at hx ⊢
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  omega

/-- pubkeyCopy changes no 8-byte read outside its 32 destination bytes. -/
theorem pubkeyCopy_read {dst src : Ptr} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok () s')
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (q : UInt64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hqd : q.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 32 ≤ q.toNat) : s'.readU64 q = s.readU64 q := by
  unfold pubkeyCopy at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  subst hs
  have e8 : (dst + 8).toNat = dst.toNat + 8 := u64_add_toNat_noWrap (by have : (8:UInt64).toNat = 8 := rfl; omega)
  have e16 : (dst + 16).toNat = dst.toNat + 16 := u64_add_toNat_noWrap (by have : (16:UInt64).toNat = 16 := rfl; omega)
  have e24 : (dst + 24).toNat = dst.toNat + 24 := u64_add_toNat_noWrap (by have : (24:UInt64).toNat = 24 := rfl; omega)
  rw [rd_wr_ne _ _ _ _ (by omega) hq (by omega), rd_wr_ne _ _ _ _ (by omega) hq (by omega),
    rd_wr_ne _ _ _ _ (by omega) hq (by omega), rd_wr_ne _ _ _ _ (by omega) hq (by omega)]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IN1 (InitMarket). Every successful InitMarket leaves, on its final state, both reserves'
    tracked cash and total shares at exactly 0 (the market's data is zeroed, and none of the
    later writes, magic, bump, timestamp, authority, the two vault keys and the two indexes,
    touch those fields). Hypothesis: the market account sits 500+ bytes below the top of memory.
    (Dec 15 2026, 11 PM: the market is now named directly as the handler's first account a0.) -/
theorem handleInit_zero {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    a0.toNat + 500 < 2 ^ 64 →
      ∀ b : UInt8, (b = 0 ∨ b = 1) → fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_SHARES = 0 := by
  unfold handleInit at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  have hn := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨_, _, -, h⟩ := hn
  try dsimp only at h
  obtain ⟨⟨⟩, z, hZ, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  intro hM
  have hD : (AccountView.dataPtr a0).toNat = a0.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hn : (MARKET_SIZE >>> 3).toNat = 27 := by decide
  have ZS := (zeroWords_spec (AccountView.dataPtr a0) (MARKET_SIZE >>> 3) _ z (by rw [hD, hn]; omega) hZ).2.2.2.2.1
  unfold wr AccountView.writeDataU64 AccountView.writeDataU8 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU8_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨⟨⟩, p1, hp1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨⟨⟩, p2, hp2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨⟨⟩, p3, hp3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  clear h
  have aMg := addr_eq a0 (ABI.accDataOffset + M_MAGIC) 88 (by decide) (by omega)
  have aBp := addr_eq a0 (ABI.accDataOffset + M_BUMP) 96 (by decide) (by omega)
  have aTs := addr_eq a0 (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have aI0 := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_INDEX)) 240 (by decide) (by omega)
  have aI1 := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_INDEX)) 288 (by decide) (by omega)
  have dA : (AccountView.dataPtr a0 + M_AUTHORITY).toNat = a0.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : M_AUTHORITY.toNat = 24 := rfl; omega), hD]; rfl
  have dS : (AccountView.dataPtr a0 + M_SOL_VAULT).toNat = a0.toNat + 144 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : M_SOL_VAULT.toNat = 56 := rfl; omega), hD]; rfl
  have dU : (AccountView.dataPtr a0 + M_USDC_VAULT).toNat = a0.toNat + 176 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : M_USDC_VAULT.toNat = 88 := rfl; omega), hD]; rfl
  have key : ∀ (q k : UInt64), q.toNat = a0.toNat + 88 + k.toNat * 8 → (k * 8).toNat = k.toNat * 8 →
      (k.toNat = 15 ∨ k.toNat = 18 ∨ k.toNat = 21 ∨ k.toNat = 24) → s'.readU64 q = 0 := by
    intro q k hq hk8 hk
    rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aI1]; omega),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aI0]; omega),
      pubkeyCopy_read hp3 (by rw [dU]; omega) q (by omega) (by rw [dU]; omega),
      pubkeyCopy_read hp2 (by rw [dS]; omega) q (by omega) (by rw [dS]; omega),
      pubkeyCopy_read hp1 (by rw [dA]; omega) q (by omega) (by rw [dA]; omega),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aTs]; omega),
      rd_wr8_ne _ _ _ _ (by omega) (by rw [aBp]; omega),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aMg]; omega)]
    have e : q = AccountView.dataPtr a0 + k * 8 :=
      UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap (by rw [hD, hk8]; omega), hD, hk8, hq])
    rw [e]
    exact ZS k (by rw [hn]; omega)
  intro b hb
  rcases hb with rfl | rfl
  · have c := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_CASH)) 208 (by decide) (by omega)
    have q := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_SHARES)) 232 (by decide) (by omega)
    constructor
    · unfold fld; rw [key _ 15 (by rw [c]; have : (15:UInt64).toNat = 15 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 18 (by rw [q]; have : (18:UInt64).toNat = 18 := rfl; omega) (by decide) (by decide)]; rfl
  · have c := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_CASH)) 256 (by decide) (by omega)
    have q := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_SHARES)) 280 (by decide) (by omega)
    constructor
    · unfold fld; rw [key _ 21 (by rw [c]; have : (21:UInt64).toNat = 21 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 24 (by rw [q]; have : (24:UInt64).toNat = 24 := rfl; omega) (by decide) (by decide)]; rfl

end Loanr.Proofs.InitCash
