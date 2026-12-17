/-
  loanr proofs, part 35: the pre-phase of Withdraw/Borrow (clock, interest update, position
  and owner checks, both debt refreshes) leaves share fields alone, and whole-instruction
  Withdraw is the ledger step "withdraw" from entry to exit, other asset untouched.
-/
import LoanrProofs.ShareKeep
import LoanrProofs.Withdraw

namespace Loanr.Proofs.ShareKeepW
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Accrue Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.VaultFrame Loanr.Proofs.PreFrames
open Loanr.Proofs.PayoutFrame Loanr.Proofs.GateFrame Loanr.Proofs.Withdraw Loanr.Proofs.ShareKeep
open Loanr.Proofs.OpenPos
open Loanr.Proofs.Pin

set_option maxHeartbeats 4000000 in
/-- PF-chain. The Withdraw/Borrow pre-phase (clock read, interest update on both reserves,
    position check without opening, owner check, debt refresh for both assets) only moves
    the stack pointer by at most 120 bytes down, and every 8-byte read at or above the entry
    stack pointer away from the 7 accrual fields and the 4 position debt/snapshot fields is
    unchanged. In particular all share fields are unchanged. -/
theorem pre6_keep {market pos owner : AccountView} {progId : Ptr} {now : UInt64} {s u1 u2 u3 u4 u5 u6 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hM : market.toNat + 500 < 2 ^ 64) (hsp : 200 ≤ s.stackSp.toNat)
    (hD08 : (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS08 : (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hD18 : (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS18 : (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64) :
    s.stackSp.toNat - 120 ≤ u6.stackSp.toNat ∧ u6.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 →
    (Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q) → (Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q) → (Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q) → (Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q) → (Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q) → (Apart (market + (ABI.accDataOffset + M_LAST_TS)) q) →
    u6.readU64 q = s.readU64 q := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eO := openOrCheck_false_state hO
  have eW := pure_state hOw
  rw [eW, eO] at hR0
  have F0 := refreshDebt_fr (by have := FA.1; have := FN.1; omega) hD08 hS08 hR0
  have F1 := refreshDebt_fr (by have := F0.1; have := FA.1; have := FN.1; omega) hD18 hS18 hR1
  refine ⟨by have := F1.1; have := F0.1; have := FA.1; have := FN.1; omega,
    by have := F1.2.1; have := F0.2.1; have := FA.2.1; have := FN.2.1; omega, ?_⟩
  intro q hq hq16 aD0 aS0 aD1 aS1 x1 x2 x3 x4 x5 x6 x7
  rw [F1.2.2 q (by have := F0.2.1; have := FA.2.1; have := FN.2.1; omega) hq16 aD1 aS1,
    F0.2.2 q (by have := FA.2.1; have := FN.2.1; omega) hq16 aD0 aS0,
    FA.2.2 q (by have := FN.2.1; omega) hq16 x1 x2 x3 x4 x5 x6 x7]
  exact FN.2.2 q hq hq16

set_option maxHeartbeats 4000000 in
theorem wd_mkt {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {req amount now : UInt64} {s u1 u2 u3 u4 u5 u6 s1 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hTS : takeShares market pos a req u6 = .ok amount s1)
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amount dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 200 ≤ s.stackSp.toNat)
    (hS1 : 544 ≤ s1.stackSp.toNat) (hS1hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (qa sa : Nat)
    (eQ : (pos + (ABI.accDataOffset + posSharesOff a)).toNat = pos.toNat + qa)
    (eS : (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))).toNat = market.toNat + sa)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (sa - 24))
    (hqs : (qa = 160 ∧ sa = 232) ∨ (qa = 168 ∧ sa = 280))
    (z1 : (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))).toNat = pos.toNat + 176)
    (z2 : (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))).toNat = pos.toNat + 184)
    (z3 : (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))).toNat = pos.toNat + 192)
    (z4 : (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))).toNat = pos.toNat + 200)
    (y1 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))).toNat = market.toNat + 240)
    (y2 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))).toNat = market.toNat + 216)
    (y3 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))).toNat = market.toNat + 224)
    (y4 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))).toNat = market.toNat + 288)
    (y5 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))).toNat = market.toNat + 264)
    (y6 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))).toNat = market.toNat + 272)
    (y7 : (market + (ABI.accDataOffset + M_LAST_TS)).toNat = market.toNat + 104)
    (q : UInt64)
    (n : Nat) (hn : n = 232 ∨ n = 280 ∨ ((144 ≤ n ∧ n ≤ 200) ∨ (8 ≤ n ∧ n ≤ 96))) (hq : q.toNat = market.toNat + n)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat) :
    u6.readU64 q = s.readU64 q ∧ s'.readU64 q = s1.readU64 q ∧
      (n ≠ sa → s'.readU64 q = s.readU64 q) := by
  have P := pre6_keep hN hA hO hOw hR0 hR1 hM hsp (by rw [z1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  have e1 : u6.readU64 q = s.readU64 q := P.2.2 q (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  have e2 : s'.readU64 q = s1.readU64 q := payout_read hRW hT hPre hS1 hS1hi q (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  refine ⟨e1, e2, fun hne => ?_⟩
  rw [e2, takeShares_frame (by have := P.1; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) hTS q (by have := P.2.1; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eQ]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eS]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eQ]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eS]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega), e1]

set_option maxHeartbeats 4000000 in
theorem wd_pos {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {req amount now : UInt64} {s u1 u2 u3 u4 u5 u6 s1 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hTS : takeShares market pos a req u6 = .ok amount s1)
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amount dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 200 ≤ s.stackSp.toNat)
    (hS1 : 544 ≤ s1.stackSp.toNat) (hS1hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (qa sa : Nat)
    (eQ : (pos + (ABI.accDataOffset + posSharesOff a)).toNat = pos.toNat + qa)
    (eS : (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))).toNat = market.toNat + sa)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (sa - 24))
    (hqs : (qa = 160 ∧ sa = 232) ∨ (qa = 168 ∧ sa = 280))
    (z1 : (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))).toNat = pos.toNat + 176)
    (z2 : (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))).toNat = pos.toNat + 184)
    (z3 : (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))).toNat = pos.toNat + 192)
    (z4 : (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))).toNat = pos.toNat + 200)
    (y1 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))).toNat = market.toNat + 240)
    (y2 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))).toNat = market.toNat + 216)
    (y3 : (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))).toNat = market.toNat + 224)
    (y4 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))).toNat = market.toNat + 288)
    (y5 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))).toNat = market.toNat + 264)
    (y6 : (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))).toNat = market.toNat + 272)
    (y7 : (market + (ABI.accDataOffset + M_LAST_TS)).toNat = market.toNat + 104)
    (q : UInt64)
    (n : Nat) (hn : n = 88 ∨ n = 160 ∨ n = 168 ∨ (128 ≤ n ∧ n ≤ 152)) (hq : q.toNat = pos.toNat + n)
    (hPL : ACC_MEM_LO.toNat ≤ pos.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat) :
    u6.readU64 q = s.readU64 q ∧ s'.readU64 q = s1.readU64 q ∧
      (n ≠ qa → s'.readU64 q = s.readU64 q) := by
  have P := pre6_keep hN hA hO hOw hR0 hR1 hM hsp (by rw [z1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  have e1 : u6.readU64 q = s.readU64 q := P.2.2 q (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  have e2 : s'.readU64 q = s1.readU64 q := payout_read hRW hT hPre hS1 hS1hi q (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)
  refine ⟨e1, e2, fun hne => ?_⟩
  rw [e2, takeShares_frame (by have := P.1; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) hTS q (by have := P.2.1; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eQ]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eS]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eQ]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eS]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eQ eS eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega), e1]

set_option maxHeartbeats 4000000 in
theorem withdraw_tail {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {req amount now : UInt64} {s u1 u2 u3 u4 u5 u6 s1 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hTS : takeShares market pos a req u6 = .ok amount s1)
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amount dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 200 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat)
    (hS1 : 544 ≤ s1.stackSp.toNat) (hS1hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    (∃ shares : UInt64,
      shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
      shares.toNat ≤ fld s market a R_SHARES ∧
      (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
        (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
      fld s' market a R_SHARES = fld s market a R_SHARES - shares.toNat ∧
      ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
        s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
          s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
        s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
          s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  have P := pre6_keep hN hA hO hOw hR0 hR1 hM hsp
    (by rw [addr_eq pos _ 176 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 184 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 192 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 200 (by decide) (by omega)]; omega)
  have u6a := P.1
  have u6b := P.2.1
  clear P
  have m_R_CASH_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have m_R_CASH_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have m_R_BORROWS_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have m_R_BORROWS_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have m_R_RESERVES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have m_R_RESERVES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have m_R_SHARES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
  have m_R_SHARES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
  have m_R_INDEX_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have m_R_INDEX_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have p_posSharesOff_0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have p_posSharesOff_1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  have p_posDebtOff_0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have p_posDebtOff_1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have p_posSnapOff_0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
  have p_posSnapOff_1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
  have m_T := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have p_mg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
  refine ⟨?_, ?_⟩
  rotate_left
  · rcases ha with rfl | rfl
    · exact ((wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).2.2 (by decide)).trans (front_magic_false hN hA hO hM hP hPM (by omega) hspP)
    · exact ((wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).2.2 (by decide)).trans (front_magic_false hN hA hO hM hP hPM (by omega) hspP)
  rcases ha with rfl | rfl
  ·
    have WQ := wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5
    have WS := wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4
    have OQ := (wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5).2.2 (by decide)
    have OS := (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4).2.2 (by decide)
    obtain ⟨shares, -, -, hle, -, -, hleS, hQ, hS, -⟩ :=
      takeShares_end_state (Or.inl rfl) hM hP hPM (by omega) (by omega) hTS
    unfold fld at hleS hS ⊢
    rw [WQ.1] at hle hQ
    rw [WS.1] at hleS hS
    rw [← WQ.2.1] at hQ
    rw [← WS.2.1] at hS
    refine ⟨shares, hle, hleS, hQ, hS, ?_⟩
    intro b hb hne
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨OS, OQ⟩
  ·
    have WQ := wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5
    have WS := wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4
    have OQ := (wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5).2.2 (by decide)
    have OS := (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4).2.2 (by decide)
    obtain ⟨shares, -, -, hle, -, -, hleS, hQ, hS, -⟩ :=
      takeShares_end_state (Or.inr rfl) hM hP hPM (by omega) (by omega) hTS
    unfold fld at hleS hS ⊢
    rw [WQ.1] at hle hQ
    rw [WS.1] at hleS hS
    rw [← WQ.2.1] at hQ
    rw [← WS.2.1] at hS
    refine ⟨shares, hle, hleS, hQ, hS, ?_⟩
    intro b hb hne
    rcases hb with rfl | rfl
    · exact ⟨OS, OQ⟩
    · exact absurd rfl hne

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem withdraw_keys {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {req amount now : UInt64} {s u1 u2 u3 u4 u5 u6 s1 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hTS : takeShares market pos a req u6 = .ok amount s1)
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amount dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 200 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat)
    (hS1 : 544 ≤ s1.stackSp.toNat) (hS1hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    KeysSame s s' market := by
  have P := pre6_keep hN hA hO hOw hR0 hR1 hM hsp
    (by rw [addr_eq pos _ 176 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 184 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 192 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 200 (by decide) (by omega)]; omega)
  have u6a := P.1
  have u6b := P.2.1
  clear P
  have m_R_CASH_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have m_R_CASH_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have m_R_BORROWS_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have m_R_BORROWS_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have m_R_RESERVES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have m_R_RESERVES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have m_R_SHARES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
  have m_R_SHARES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
  have m_R_INDEX_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have m_R_INDEX_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have p_posSharesOff_0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have p_posSharesOff_1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  have p_posDebtOff_0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have p_posDebtOff_1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have p_posSnapOff_0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
  have p_posSnapOff_1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
  have m_T := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have p_mg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
  refine keysSame_of hM (fun q n hn hq => ?_)
  rcases ha with rfl | rfl
  · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4).2.2 (by omega)
  · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4).2.2 (by omega)


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK3 (ledger step "withdraw", entry to exit). Every successful Withdraw, from the entry
    state s to the final state s': some shares <= what the position held at entry and <= the
    reserve's total at entry come off both the position and the reserve's total, and the
    other asset's total shares and the position's shares in it are unchanged. This covers
    the whole instruction (pre-phase, takeShares, borrow-limit check, signed transfer out).
    Assumptions: layout as SK2, 200+ bytes of stack at entry, and at the state s1 after
    takeShares 544+ bytes of stack below STACK_MEM_HI (as WD4), transfer preconditions. -/
theorem handleWithdraw_shares_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      ((∃ shares : UInt64,
        shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
        shares.toNat ≤ fld s market a R_SHARES ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
        fld s' market a R_SHARES = fld s market a R_SHARES - shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
            s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC) ∧ KeysSame s s' market) := by
  unfold handleWithdraw at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u2, hA, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u3, hO, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u4, hOw, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u5, hR0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u6, hR1, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨amount, s1, hTS, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, s2, hRW, h⟩ := hn
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, s1, s2, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP hS1 hS1hi =>
    ⟨withdraw_tail hN hA hO hOw hR0 hR1 hTS hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspM hspP hS1 hS1hi, withdraw_keys hN hA hO hOw hR0 hR1 hTS hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspM hspP hS1 hS1hi⟩⟩

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem withdraw_links {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {req amount now : UInt64} {s u1 u2 u3 u4 u5 u6 s1 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hTS : takeShares market pos a req u6 = .ok amount s1)
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amount dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 200 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat)
    (hS1 : 544 ≤ s1.stackSp.toNat) (hS1hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
  have P := pre6_keep hN hA hO hOw hR0 hR1 hM hsp
    (by rw [addr_eq pos _ 176 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 184 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 192 (by decide) (by omega)]; omega)
    (by rw [addr_eq pos _ 200 (by decide) (by omega)]; omega)
  have u6a := P.1
  have u6b := P.2.1
  clear P
  have m_R_CASH_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have m_R_CASH_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have m_R_BORROWS_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have m_R_BORROWS_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have m_R_RESERVES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have m_R_RESERVES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have m_R_SHARES_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
  have m_R_SHARES_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
  have m_R_INDEX_0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have m_R_INDEX_1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have p_posSharesOff_0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have p_posSharesOff_1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  have p_posDebtOff_0 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have p_posDebtOff_1 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have p_posSnapOff_0 := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
  have p_posSnapOff_1 := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
  have m_T := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  have p_mg := addr_eq pos (ABI.accDataOffset + P_MAGIC) 88 (by decide) (by omega)
  have m_mg := addr_eq market (ABI.accDataOffset + M_MAGIC) 88 (by decide) (by omega)
  have PM : readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) := by
    refine pk_frame (fun j hj => ?_)
    have ej := pm_addr hP j hj
    have dj := pos_dom hj
    rcases ha with rfl | rfl
    · exact (wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5).2.2 (pm_ne hj (by decide))
    · exact (wd_pos hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5).2.2 (pm_ne hj (by decide))
  have KM : readPubkey s' (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) := by
    refine pk_frame (fun j hj => ?_)
    have ej := key_addr8 hM j hj
    have dj := key_dom hj
    rcases ha with rfl | rfl
    · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4).2.2 (key_ne hj (by decide))
    · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4).2.2 (key_ne hj (by decide))
  have LK := openOrCheck_link hP hM hPM hO
  have F1 : readPubkey u3 (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) := by
    have e3 := openOrCheck_false_state hO
    subst e3
    exact pk_frame (fun j hj => have X := fq_pos (pm_addr hP j hj) hj hP hPM hspP; front_q hN hA hM (Nat.le_trans (by decide) hsp) _ X.1 X.2.1 X.2.2)
  have F2 : readPubkey u3 (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) := by
    have e3 := openOrCheck_false_state hO
    subst e3
    exact pk_frame (fun j hj => have X := fq_key (key_addr8 hM j hj) hj hM hspM; front_q hN hA hM (Nat.le_trans (by decide) hsp) _ X.1 X.2.1 X.2.2)
  refine ⟨?_, PM, ?_⟩
  · rcases ha with rfl | rfl
    · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 160 232 p_posSharesOff_0 m_R_SHARES_0 m_R_CASH_0 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4).2.2 (by decide)
    · exact (wd_mkt hN hA hO hOw hR0 hR1 hTS hRW hT hPre hM hP hPM (by omega) hS1 hS1hi 168 280 p_posSharesOff_1 m_R_SHARES_1 m_R_CASH_1 (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4).2.2 (by decide)
  · rw [PM, KM, ← F1, ← F2]
    exact LK

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK3 (ledger step "withdraw", entry to exit). Every successful Withdraw, from the entry
    state s to the final state s': some shares <= what the position held at entry and <= the
    reserve's total at entry come off both the position and the reserve's total, and the
    other asset's total shares and the position's shares in it are unchanged. This covers
    the whole instruction (pre-phase, takeShares, borrow-limit check, signed transfer out).
    Assumptions: layout as SK2, 200+ bytes of stack at entry, and at the state s1 after
    takeShares 544+ bytes of stack below STACK_MEM_HI (as WD4), transfer preconditions. -/
theorem handleWithdraw_links_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market))) := by
  unfold handleWithdraw at h
  svm_peel_all h
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨now, u1, hN, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u2, hA, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u3, hO, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u4, hOw, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u5, hR0, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u6, hR1, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨amount, s1, hTS, h⟩ := hn
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, s2, hRW, h⟩ := hn
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, s1, s2, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, checkMarket_magic0 (by assumption), fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP hS1 hS1hi =>
    withdraw_links hN hA hO hOw hR0 hR1 hTS hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspM hspP hS1 hS1hi⟩

theorem handleWithdraw_shares_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (s1 s2 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∃ shares : UInt64,
        shares.toNat ≤ (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat ∧
        shares.toNat ≤ fld s market a R_SHARES ∧
        (s'.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat =
          (s.readU64 (pos + (ABI.accDataOffset + posSharesOff a))).toNat - shares.toNat ∧
        fld s' market a R_SHARES = fld s market a R_SHARES - shares.toNat ∧
        ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
          s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
            s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
          s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
            s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))) ∧
      s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  obtain ⟨market, pos, tokenProg, vault, userTok, -, -, a, s1, s2, -, H⟩ := handleWithdraw_shares_entry_pin h
  exact ⟨market, pos, tokenProg, vault, userTok, a, s1, s2, fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 => (H x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).1⟩

end Loanr.Proofs.ShareKeepW
