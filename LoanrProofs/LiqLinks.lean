/-
  loanr proofs, part 52b: Liquidate keeps the market magic and leaves both touched positions
  with their stored market key equal to the market account's key (for the Init assumption).
-/
import LoanrProofs.ShareLiqEntry

namespace Loanr.Proofs.LiqLinks
open Loanr.Proofs.ShareLiqEntry
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.SolvencySource Loanr.Proofs.Accrue
open Loanr.Proofs.Liquidate Loanr.Proofs.WriteOffFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.LiquidateMath Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos

theorem ky_mk {X q : UInt64} {a j n : Nat} (hX : X.toNat = a + j) (hq : q.toNat = a + n)
    (hn : n ≤ 96) (hj : 104 ≤ j) : Apart X q := by unfold Apart; omega
theorem kz_mk {X q : UInt64} {a j n : Nat} (hX : X.toNat = a + j) (hq : q.toNat = a + n)
    (hn : 128 ≤ n ∧ n ≤ 152) (hj : 160 ≤ j) : Apart X q := by unfold Apart; omega
theorem ko_out {q : UInt64} {a b n : Nat} (hq : q.toNat = a + n) (hn : n ≤ 200)
    (h : b + 500 ≤ a ∨ a + 500 ≤ b) : q.toNat + 8 ≤ b + 88 ∨ b + 216 ≤ q.toNat := by omega
theorem pos_dom2 {j : UInt64} (hj : j.toNat ≤ 24) : 128 ≤ 128 + j.toNat ∧ 128 + j.toNat ≤ 152 := by omega
theorem key_dom2 {j : UInt64} (hj : j.toNat ≤ 24) : 8 + j.toNat ≤ 96 := by omega

set_option maxHeartbeats 16000000 in
/-- IS-L. Liquidate: market magic unchanged; at exit both positions' stored market keys equal
    the market account's key. -/
theorem liq_links {market pos liqPos liqDTok dVault owner : AccountView} {progId : Ptr} {now : UInt64}
    {da ca : UInt8} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO1 : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hO2 : openOrCheckPosition liqPos market owner progId true u3 = .ok () u4)
    (hda : da = 0 ∨ da = 1) (hca : ca = 0 ∨ ca = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hLM : liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat)
    (hLP : liqPos.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqPos.toNat)
    (hPL : ACC_MEM_LO.toNat ≤ pos.toNat) (hLL : ACC_MEM_LO.toNat ≤ liqPos.toNat)
    (h2 : liqDTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ liqDTok.toNat)
    (h3 : liqDTok.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ liqDTok.toNat)
    (h5 : dVault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dVault.toNat)
    (h6 : dVault.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ dVault.toNat)
    (hsp : 400 ≤ s.stackSp.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) (hspL : s.stackSp.toNat ≤ liqPos.toNat)
    (hu4 : u4.stackSp.toNat ≤ s.stackSp.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h1 : liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat)
    (h4 : dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat)
    (tfr : ∀ q : UInt64, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
        (q.toNat + 8 ≤ liqDTok.toNat ∨ liqDTok.toNat + 253 ≤ q.toNat) →
        (q.toNat + 8 ≤ dVault.toNat ∨ dVault.toNat + 253 ≤ q.toNat) →
        Apart (pos + (ABI.accDataOffset + posDebtOff da)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_BORROWS))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff da + R_CASH))) q →
        Apart (pos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (liqPos + (ABI.accDataOffset + posSharesOff ca)) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
        Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
        Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
        s'.readU64 q = t.readU64 q)
    (midq : ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      t.readU64 q = u4.readU64 q)
    (back : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      t.readU64 q = s.readU64 q) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) ∧
      readPubkey s' (AccountView.dataPtr liqPos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
  have xD0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by have := hP; omega)
  have xD1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by have := hP; omega)
  have xN0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by have := hP; omega)
  have xN1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by have := hP; omega)
  have xQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by have := hP; omega)
  have xQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by have := hP; omega)
  have xT := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by have := hM; omega)
  have xB0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by have := hM; omega)
  have xR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by have := hM; omega)
  have xI0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by have := hM; omega)
  have xB1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by have := hM; omega)
  have xR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by have := hM; omega)
  have xI1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by have := hM; omega)
  have xC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by have := hM; omega)
  have xC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by have := hM; omega)
  have yQ0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by have := hL; omega)
  have yQ1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by have := hL; omega)
  have yD0 := addr_eq liqPos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by have := hL; omega)
  have yD1 := addr_eq liqPos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by have := hL; omega)
  have yN0 := addr_eq liqPos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by have := hL; omega)
  have yN1 := addr_eq liqPos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by have := hL; omega)
  have FM : ∀ (q : UInt64) (n : Nat), q.toNat = market.toNat + n → n ≤ 96 → s'.readU64 q = s.readU64 q := by
    intro q n hq hn
    have n4 : n ≤ 400 := Nat.le_trans hn (by decide)
    have n2 : n ≤ 200 := Nat.le_trans hn (by decide)
    rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xB0 hq hn (by decide)) (ky_mk xC0 hq hn (by decide)) (mx_far xQ0 hq hPM (by decide) n4) (mx_far yQ0 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD0 hq hLM (by decide) n4) (mx_far yN0 hq hLM (by decide) n4) (ky_mk xI0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (ky_mk xR0 hq hn (by decide)) (ky_mk xI1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (ky_mk xR1 hq hn (by decide)) (ky_mk xT hq hn (by decide)) (ko_out hq n2 hLM)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xB0 hq hn (by decide)) (ky_mk xC0 hq hn (by decide)) (mx_far xQ1 hq hPM (by decide) n4) (mx_far yQ1 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD1 hq hLM (by decide) n4) (mx_far yN1 hq hLM (by decide) n4) (ky_mk xI0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (ky_mk xR0 hq hn (by decide)) (ky_mk xI1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (ky_mk xR1 hq hn (by decide)) (ky_mk xT hq hn (by decide)) (ko_out hq n2 hLM)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD1 hq hPM (by decide) n4) (ky_mk xB1 hq hn (by decide)) (ky_mk xC1 hq hn (by decide)) (mx_far xQ0 hq hPM (by decide) n4) (mx_far yQ0 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD0 hq hLM (by decide) n4) (mx_far yN0 hq hLM (by decide) n4) (ky_mk xI0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (ky_mk xR0 hq hn (by decide)) (ky_mk xI1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (ky_mk xR1 hq hn (by decide)) (ky_mk xT hq hn (by decide)) (ko_out hq n2 hLM)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD1 hq hPM (by decide) n4) (ky_mk xB1 hq hn (by decide)) (ky_mk xC1 hq hn (by decide)) (mx_far xQ1 hq hPM (by decide) n4) (mx_far yQ1 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact back q (mx_ge hq hspM) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD1 hq hLM (by decide) n4) (mx_far yN1 hq hLM (by decide) n4) (ky_mk xI0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (ky_mk xR0 hq hn (by decide)) (ky_mk xI1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (ky_mk xR1 hq hn (by decide)) (ky_mk xT hq hn (by decide)) (ko_out hq n2 hLM)
  have FP : ∀ (q : UInt64) (n : Nat), q.toNat = pos.toNat + n → (128 ≤ n ∧ n ≤ 152) → s'.readU64 q = s.readU64 q := by
    intro q n hq hn
    have n4 : n ≤ 400 := Nat.le_trans hn.2 (by decide)
    have n2 : n ≤ 200 := Nat.le_trans hn.2 (by decide)
    rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
    · rw [tfr q (mx_ge hq hPL) (mx_16 hq hP n4) (mx_tok hq h2 n2) (mx_tok hq h5 n2) (kz_mk xD0 hq hn (by decide)) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xC0 hq (Or.symm hPM) (by decide) n4) (kz_mk xQ0 hq hn (by decide)) (mx_far yQ0 hq hLP (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (kz_mk xD0 hq hn (by decide)) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (kz_mk xD1 hq hn (by decide))]
      exact back q (mx_ge hq hspP) (mx_16 hq hP n4) (kz_mk xD0 hq hn (by decide)) (kz_mk xN0 hq hn (by decide)) (kz_mk xD1 hq hn (by decide)) (kz_mk xN1 hq hn (by decide)) (mx_far yD0 hq hLP (by decide) n4) (mx_far yN0 hq hLP (by decide) n4) (mx_far xI0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xI1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xT hq (Or.symm hPM) (by decide) n4) (ko_out hq n2 hLP)
    · rw [tfr q (mx_ge hq hPL) (mx_16 hq hP n4) (mx_tok hq h2 n2) (mx_tok hq h5 n2) (kz_mk xD0 hq hn (by decide)) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xC0 hq (Or.symm hPM) (by decide) n4) (kz_mk xQ1 hq hn (by decide)) (mx_far yQ1 hq hLP (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (kz_mk xD0 hq hn (by decide)) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (kz_mk xD1 hq hn (by decide))]
      exact back q (mx_ge hq hspP) (mx_16 hq hP n4) (kz_mk xD0 hq hn (by decide)) (kz_mk xN0 hq hn (by decide)) (kz_mk xD1 hq hn (by decide)) (kz_mk xN1 hq hn (by decide)) (mx_far yD1 hq hLP (by decide) n4) (mx_far yN1 hq hLP (by decide) n4) (mx_far xI0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xI1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xT hq (Or.symm hPM) (by decide) n4) (ko_out hq n2 hLP)
    · rw [tfr q (mx_ge hq hPL) (mx_16 hq hP n4) (mx_tok hq h2 n2) (mx_tok hq h5 n2) (kz_mk xD1 hq hn (by decide)) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xC1 hq (Or.symm hPM) (by decide) n4) (kz_mk xQ0 hq hn (by decide)) (mx_far yQ0 hq hLP (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (kz_mk xD0 hq hn (by decide)) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (kz_mk xD1 hq hn (by decide))]
      exact back q (mx_ge hq hspP) (mx_16 hq hP n4) (kz_mk xD0 hq hn (by decide)) (kz_mk xN0 hq hn (by decide)) (kz_mk xD1 hq hn (by decide)) (kz_mk xN1 hq hn (by decide)) (mx_far yD0 hq hLP (by decide) n4) (mx_far yN0 hq hLP (by decide) n4) (mx_far xI0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xI1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xT hq (Or.symm hPM) (by decide) n4) (ko_out hq n2 hLP)
    · rw [tfr q (mx_ge hq hPL) (mx_16 hq hP n4) (mx_tok hq h2 n2) (mx_tok hq h5 n2) (kz_mk xD1 hq hn (by decide)) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xC1 hq (Or.symm hPM) (by decide) n4) (kz_mk xQ1 hq hn (by decide)) (mx_far yQ1 hq hLP (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (kz_mk xD0 hq hn (by decide)) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (kz_mk xD1 hq hn (by decide))]
      exact back q (mx_ge hq hspP) (mx_16 hq hP n4) (kz_mk xD0 hq hn (by decide)) (kz_mk xN0 hq hn (by decide)) (kz_mk xD1 hq hn (by decide)) (kz_mk xN1 hq hn (by decide)) (mx_far yD1 hq hLP (by decide) n4) (mx_far yN1 hq hLP (by decide) n4) (mx_far xI0 hq (Or.symm hPM) (by decide) n4) (mx_far xB0 hq (Or.symm hPM) (by decide) n4) (mx_far xR0 hq (Or.symm hPM) (by decide) n4) (mx_far xI1 hq (Or.symm hPM) (by decide) n4) (mx_far xB1 hq (Or.symm hPM) (by decide) n4) (mx_far xR1 hq (Or.symm hPM) (by decide) n4) (mx_far xT hq (Or.symm hPM) (by decide) n4) (ko_out hq n2 hLP)
  have FMm : ∀ (q : UInt64) (n : Nat), q.toNat = market.toNat + n → n ≤ 96 → s'.readU64 q = u4.readU64 q := by
    intro q n hq hn
    have n4 : n ≤ 400 := Nat.le_trans hn (by decide)
    have n2 : n ≤ 200 := Nat.le_trans hn (by decide)
    rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xB0 hq hn (by decide)) (ky_mk xC0 hq hn (by decide)) (mx_far xQ0 hq hPM (by decide) n4) (mx_far yQ0 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspM)) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD0 hq hLM (by decide) n4) (mx_far yN0 hq hLM (by decide) n4)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xB0 hq hn (by decide)) (ky_mk xC0 hq hn (by decide)) (mx_far xQ1 hq hPM (by decide) n4) (mx_far yQ1 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspM)) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD1 hq hLM (by decide) n4) (mx_far yN1 hq hLM (by decide) n4)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD1 hq hPM (by decide) n4) (ky_mk xB1 hq hn (by decide)) (ky_mk xC1 hq hn (by decide)) (mx_far xQ0 hq hPM (by decide) n4) (mx_far yQ0 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspM)) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD0 hq hLM (by decide) n4) (mx_far yN0 hq hLM (by decide) n4)
    · rw [tfr q (mx_ge hq hML) (mx_16 hq hM n4) (mx_tok hq h1 n2) (mx_tok hq h4 n2) (mx_far xD1 hq hPM (by decide) n4) (ky_mk xB1 hq hn (by decide)) (ky_mk xC1 hq hn (by decide)) (mx_far xQ1 hq hPM (by decide) n4) (mx_far yQ1 hq hLM (by decide) n4) (ky_mk xR0 hq hn (by decide)) (ky_mk xB0 hq hn (by decide)) (mx_far xD0 hq hPM (by decide) n4) (ky_mk xR1 hq hn (by decide)) (ky_mk xB1 hq hn (by decide)) (mx_far xD1 hq hPM (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspM)) (mx_16 hq hM n4) (mx_far xD0 hq hPM (by decide) n4) (mx_far xN0 hq hPM (by decide) n4) (mx_far xD1 hq hPM (by decide) n4) (mx_far xN1 hq hPM (by decide) n4) (mx_far yD1 hq hLM (by decide) n4) (mx_far yN1 hq hLM (by decide) n4)
  have FL : ∀ (q : UInt64) (n : Nat), q.toNat = liqPos.toNat + n → (128 ≤ n ∧ n ≤ 152) → s'.readU64 q = u4.readU64 q := by
    intro q n hq hn
    have n4 : n ≤ 400 := Nat.le_trans hn.2 (by decide)
    have n2 : n ≤ 200 := Nat.le_trans hn.2 (by decide)
    rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
    · rw [tfr q (mx_ge hq hLL) (mx_16 hq hL n4) (mx_tok hq h3 n2) (mx_tok hq h6 n2) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xC0 hq (Or.symm hLM) (by decide) n4) (mx_far xQ0 hq (Or.symm hLP) (by decide) n4) (kz_mk yQ0 hq hn (by decide)) (mx_far xR0 hq (Or.symm hLM) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xR1 hq (Or.symm hLM) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspL)) (mx_16 hq hL n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xN0 hq (Or.symm hLP) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xN1 hq (Or.symm hLP) (by decide) n4) (kz_mk yD0 hq hn (by decide)) (kz_mk yN0 hq hn (by decide))
    · rw [tfr q (mx_ge hq hLL) (mx_16 hq hL n4) (mx_tok hq h3 n2) (mx_tok hq h6 n2) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xC0 hq (Or.symm hLM) (by decide) n4) (mx_far xQ1 hq (Or.symm hLP) (by decide) n4) (kz_mk yQ1 hq hn (by decide)) (mx_far xR0 hq (Or.symm hLM) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xR1 hq (Or.symm hLM) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspL)) (mx_16 hq hL n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xN0 hq (Or.symm hLP) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xN1 hq (Or.symm hLP) (by decide) n4) (kz_mk yD1 hq hn (by decide)) (kz_mk yN1 hq hn (by decide))
    · rw [tfr q (mx_ge hq hLL) (mx_16 hq hL n4) (mx_tok hq h3 n2) (mx_tok hq h6 n2) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xC1 hq (Or.symm hLM) (by decide) n4) (mx_far xQ0 hq (Or.symm hLP) (by decide) n4) (kz_mk yQ0 hq hn (by decide)) (mx_far xR0 hq (Or.symm hLM) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xR1 hq (Or.symm hLM) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspL)) (mx_16 hq hL n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xN0 hq (Or.symm hLP) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xN1 hq (Or.symm hLP) (by decide) n4) (kz_mk yD0 hq hn (by decide)) (kz_mk yN0 hq hn (by decide))
    · rw [tfr q (mx_ge hq hLL) (mx_16 hq hL n4) (mx_tok hq h3 n2) (mx_tok hq h6 n2) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xC1 hq (Or.symm hLM) (by decide) n4) (mx_far xQ1 hq (Or.symm hLP) (by decide) n4) (kz_mk yQ1 hq hn (by decide)) (mx_far xR0 hq (Or.symm hLM) (by decide) n4) (mx_far xB0 hq (Or.symm hLM) (by decide) n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xR1 hq (Or.symm hLM) (by decide) n4) (mx_far xB1 hq (Or.symm hLM) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4)]
      exact midq q (Nat.le_trans hu4 (mx_ge hq hspL)) (mx_16 hq hL n4) (mx_far xD0 hq (Or.symm hLP) (by decide) n4) (mx_far xN0 hq (Or.symm hLP) (by decide) n4) (mx_far xD1 hq (Or.symm hLP) (by decide) n4) (mx_far xN1 hq (Or.symm hLP) (by decide) n4) (kz_mk yD1 hq hn (by decide)) (kz_mk yN1 hq hn (by decide))
  have LK1 := openOrCheck_link hP hM hPM hO1
  have LK2 := openOrCheck_link hL hM hLM hO2
  have h128 : 128 ≤ s.stackSp.toNat := Nat.le_trans (by decide) hsp
  have PMs : readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) :=
    pk_frame (fun j hj => FP _ _ (pm_addr hP j hj) (pos_dom2 hj))
  have KMs : readPubkey s' (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) :=
    pk_frame (fun j hj => FM _ _ (key_addr8 hM j hj) (key_dom2 hj))
  have LMs : readPubkey s' (AccountView.dataPtr liqPos + P_MARKET) = readPubkey u4 (AccountView.dataPtr liqPos + P_MARKET) :=
    pk_frame (fun j hj => FL _ _ (pm_addr hL j hj) (pos_dom2 hj))
  have KMu : readPubkey s' (AccountView.keyPtr market) = readPubkey u4 (AccountView.keyPtr market) :=
    pk_frame (fun j hj => FMm _ _ (key_addr8 hM j hj) (key_dom2 hj))
  have F1 : readPubkey u3 (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) := by
    have e3 := openOrCheck_false_state hO1
    subst e3
    exact pk_frame (fun j hj => have X := fq_pos (pm_addr hP j hj) hj hP hPM hspP; front_q hN hA hM h128 _ X.1 X.2.1 X.2.2)
  have F2 : readPubkey u3 (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) := by
    have e3 := openOrCheck_false_state hO1
    subst e3
    exact pk_frame (fun j hj => have X := fq_key (key_addr8 hM j hj) hj hM hspM; front_q hN hA hM h128 _ X.1 X.2.1 X.2.2)
  refine ⟨FM _ 88 (addr_eq market (ABI.accDataOffset + M_MAGIC) 88 (by decide) (by have := hM; omega)) (by decide), ?_, ?_⟩
  · rw [PMs, KMs, ← F1, ← F2]
    exact LK1
  · rw [LMs, KMu]
    exact LK2

set_option maxHeartbeats 16000000 in
/-- L6 (ledger step "move", entry to exit). Every successful Liquidate, from the entry state s
    to the final state s': some shares (<= what the liquidated position held at entry) come
    off that position's collateral shares; the reserve's total shares are unchanged; the other
    asset's total and the position's other-asset shares are unchanged; and either the
    liquidator's position (already open) gains exactly those shares with its other-asset
    shares unchanged, or it was opened by this Liquidate and now holds exactly those shares,
    with 0 in the other asset. Hypotheses: as L5, with stack facts at entry instead (400+
    bytes of stack, stack below the market and both positions). -/
theorem handleLiquidate_links_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧ (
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
      400 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ liqPos.toNat →
      (s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) ∧
      readPubkey s' (AccountView.dataPtr liqPos + P_MARKET) = readPubkey s' (AccountView.keyPtr market))) := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, debt, held, sw,
    t, s1, s2, m0, now, u1, u2, u3, u4, u5, u6, u7, u8, owner, pS, pU, pp,
    hPin, hN, hA, hO1, hO2, hOw, hR0, hR1, hR2, hLq, hX⟩ := handleLiquidate_share_step_pre h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, s2, hPin, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP hspL
  have FR := liq_front hN hA hO1 hO2 hM hL (by omega) hLM hspL
  obtain ⟨bD0, -⟩ := addr_small _ _ hP (offD _ (Or.inl rfl))
  obtain ⟨bD1, -⟩ := addr_small _ _ hP (offD _ (Or.inr rfl))
  have oN0 : (ABI.accDataOffset + posSnapOff (0:UInt8)).toNat ≤ 400 := by decide
  have oN1 : (ABI.accDataOffset + posSnapOff (1:UInt8)).toNat ≤ 400 := by decide
  have oNc : (ABI.accDataOffset + posSnapOff ca).toNat ≤ 400 := by rcases hca with rfl | rfl <;> decide
  obtain ⟨bN0, -⟩ := addr_small _ _ hP oN0
  obtain ⟨bN1, -⟩ := addr_small _ _ hP oN1
  obtain ⟨bDc, -⟩ := addr_small _ _ hL (offD _ hca)
  obtain ⟨bNc, -⟩ := addr_small _ _ hL oNc
  have MID := liq_mid hOw hR0 hR1 hR2 hLq (by have := FR.1; omega)
    (by rw [bD0]; have := offD _ (Or.inl (rfl : (0:UInt8) = 0)); omega)
    (by rw [bN0]; omega)
    (by rw [bD1]; have := offD _ (Or.inr (rfl : (1:UInt8) = 1)); omega)
    (by rw [bN1]; omega)
    (by rw [bDc]; have := offD _ hca; omega)
    (by rw [bNc]; omega)
  clear bD0 bD1 bN0 bN1 bDc bNc
  obtain ⟨rdT, tfr, hle, hQ, hLq, hS⟩ := hX hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
    (by have := MID.1; have := FR.1; omega) (by have := MID.2.1; have := FR.2.1; omega)
    (by have := MID.2.1; have := FR.2.1; omega)
  generalize (if sw ≤ held then sw else held) = shares at hle hQ hLq
  have midq : ∀ q : UInt64, u4.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      t.readU64 q = u4.readU64 q := by
    intro q hq hq16 a1 a2 a3 a4 a5 a6
    rw [rdT q (Nat.le_trans MID.2.1 hq) hq16]
    exact MID.2.2 q hq hq16 a1 a2 a3 a4 a5 a6
  have back : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      (q.toNat + 8 ≤ liqPos.toNat + 88 ∨ liqPos.toNat + 216 ≤ q.toNat) →
      t.readU64 q = s.readU64 q := by
    intro q hq hq16 a1 a2 a3 a4 a5 a6 x1 x2 x3 x4 x5 x6 x7 hfar
    rw [midq q (Nat.le_trans FR.2.1 hq) hq16 a1 a2 a3 a4 a5 a6]
    exact FR.2.2.1 q hq hq16 x1 x2 x3 x4 x5 x6 x7 hfar
  have backL : (∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      u4.readU64 q = s.readU64 q) → ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
      Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q →
      Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q →
      Apart (liqPos + (ABI.accDataOffset + posDebtOff ca)) q →
      Apart (liqPos + (ABI.accDataOffset + posSnapOff ca)) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q →
      Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q →
      Apart (market + (ABI.accDataOffset + M_LAST_TS)) q →
      t.readU64 q = s.readU64 q := by
    intro hfl q hq hq16 a1 a2 a3 a4 a5 a6 x1 x2 x3 x4 x5 x6 x7
    rw [midq q (Nat.le_trans FR.2.1 hq) hq16 a1 a2 a3 a4 a5 a6]
    exact hfl q hq hq16 x1 x2 x3 x4 x5 x6 x7
  exact liq_links hN hA hO1 hO2 hda hca hM hP hL hPM hLM hLP hPL hLL h2 h3 h5 h6 hsp hspP hspL FR.2.1 hML hspM h1 h4 tfr midq back

end Loanr.Proofs.LiqLinks
