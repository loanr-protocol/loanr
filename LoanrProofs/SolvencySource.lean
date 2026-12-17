/-
  loanr proofs, part 6b: solvency pieces tied to the program's own functions
  (source level): totalAssets matches the model's assets, and a successful
  takeShares never lowers the share price of the shares left behind.
-/
import LoanrProofs.Solvency

namespace Loanr.Proofs.SolvencySource
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Loanr.Params Loanr.Layout Loanr.Program Loanr.MathOps Loanr.Proofs.Gates Loanr.Proofs.Solvency

/-- totalAssets returns exactly the model's assets (cash + borrows) - reserve,
    read from the reserve as the instruction ran, and changes nothing. -/
theorem totalAssets_ok {market : AccountView} {a : UInt8} {v : UInt64} {s s' : SvmState}
    (h : totalAssets market a s = .ok v s') :
    s' = s ∧
    v.toNat = assets (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH)))).toNat
                     (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS)))).toNat
                     (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_RESERVES)))).toNat := by
  unfold totalAssets rd at h
  svm_peel_all h
  obtain ⟨hv, hs⟩ := (pure_ok_iff _ _ _ _).mp h
  refine ⟨hs, ?_⟩
  subst hv
  generalize s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) = c at hg ⊢
  generalize s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) = b at hg ⊢
  generalize s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_RESERVES))) = r
  unfold satSub assets
  have hcb : (c + b).toNat = c.toNat + b.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hg
  split
  · rename_i hge
    have hge' := UInt64.le_iff_toNat_le.mp hge
    rw [UInt64.toNat_sub_of_le _ _ hge, hcb]
  · rename_i hlt
    have hlt' : (c + b).toNat < r.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr hlt; omega
    rw [hcb] at hlt'
    simp; omega

/-- A successful withdraw step (takeShares) never lowers the share price of the
    shares left behind: with A = totalAssets and S = total shares read as the
    instruction ran, A * (S - shares) <= (A - amount) * S. Assumes 8 bytes of
    stack room for the 128-bit division. -/
theorem takeShares_price_nondecreasing {market pos : AccountView} {a : UInt8} {req amount : UInt64}
    {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : takeShares market pos a req s = .ok amount s') :
    ∃ shares A : UInt64,
      totalAssets market a s = .ok A s ∧
      0 < shares.toNat ∧
      shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
      A.toNat * ((s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES)))).toNat - shares.toNat)
        ≤ (A.toNat - amount.toNat) * (s.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_SHARES)))).toNat := by
  obtain ⟨shares, s1, _, hpos, hheld, hsta, hamt, _⟩ := takeShares_ok h
  rcases sharesToAmount_ok hsp hsta with h0 | ⟨A, hA, hle⟩
  · subst h0; simp at hamt
  · exact ⟨shares, A, hA, hpos, hheld, withdraw_price_nondecreasing _ _ _ _ hle⟩

end Loanr.Proofs.SolvencySource
