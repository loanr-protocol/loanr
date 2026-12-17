/-
  loanr proofs (Dec 16 2026): InitMarket leaves every reserve accounting field at 0,
  so supplier assets (cash + borrows - reserve) start at 0, and the InitMarket audit trail.
-/
import LoanrProofs.InitCash
import LoanrProofs.SolvencySource

namespace Loanr.Proofs.InitFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame Loanr.Proofs.InitCash

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IN1+ (InitMarket, every reserve accounting field). Every successful InitMarket leaves, on its final state, both reserves' tracked cash, total borrows, protocol reserve and total shares at exactly 0. Same argument as IN1 (handleInit_zero): the data is zeroed and no later write touches these words. Hypothesis: the market account sits 500+ bytes below the top of memory. -/
theorem handleInit_zero_full {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    a0.toNat + 500 < 2 ^ 64 →
      ∀ b : UInt8, (b = 0 ∨ b = 1) → fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_BORROWS = 0 ∧ fld s' a0 b R_RESERVES = 0 ∧ fld s' a0 b R_SHARES = 0 := by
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
      (k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24) → s'.readU64 q = 0 := by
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
    have d := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_BORROWS)) 216 (by decide) (by omega)
    have e := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_RESERVES)) 224 (by decide) (by omega)
    have q := addr_eq a0 (ABI.accDataOffset + (reserveOff 0 + R_SHARES)) 232 (by decide) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fld; rw [key _ 15 (by rw [c]; have : (15:UInt64).toNat = 15 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 16 (by rw [d]; have : (16:UInt64).toNat = 16 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 17 (by rw [e]; have : (17:UInt64).toNat = 17 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 18 (by rw [q]; have : (18:UInt64).toNat = 18 := rfl; omega) (by decide) (by decide)]; rfl
  · have c := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_CASH)) 256 (by decide) (by omega)
    have d := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_BORROWS)) 264 (by decide) (by omega)
    have e := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_RESERVES)) 272 (by decide) (by omega)
    have q := addr_eq a0 (ABI.accDataOffset + (reserveOff 1 + R_SHARES)) 280 (by decide) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fld; rw [key _ 21 (by rw [c]; have : (21:UInt64).toNat = 21 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 22 (by rw [d]; have : (22:UInt64).toNat = 22 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 23 (by rw [e]; have : (23:UInt64).toNat = 23 := rfl; omega) (by decide) (by decide)]; rfl
    · unfold fld; rw [key _ 24 (by rw [q]; have : (24:UInt64).toNat = 24 := rfl; omega) (by decide) (by decide)]; rfl

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IN-M (InitMarket marks the market). After a successful InitMarket the magic word of the market is MARKET_MAGIC (nonzero), so a second InitMarket on the same account fails its magic = 0 check (InitOnce.handleInit_fresh), and checkMarket in every other handler passes the magic test. Hypothesis: the market sits 500+ bytes below the top of memory. -/
theorem handleInit_magic {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    a0.toNat + 500 < 2 ^ 64 →
      s'.readU64 (a0 + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC := by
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
  rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aI1]; omega),
    rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aI0]; omega),
    pubkeyCopy_read hp3 (by rw [dU]; omega) _ (by omega) (by rw [dU]; omega),
    pubkeyCopy_read hp2 (by rw [dS]; omega) _ (by omega) (by rw [dS]; omega),
    pubkeyCopy_read hp1 (by rw [dA]; omega) _ (by omega) (by rw [dA]; omega),
    rd_wr_ne _ _ _ _ (by omega) (by omega) (by rw [aTs]; omega),
    rd_wr8_ne _ _ _ _ (by omega) (by rw [aBp]; omega)]
  exact SvmState.readU64_writeU64_same _ _ _

end Loanr.Proofs.InitFull
