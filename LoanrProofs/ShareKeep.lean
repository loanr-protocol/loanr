/-
  loanr proofs, part 34: Repay leaves every share field alone (whole instruction).
-/
import LoanrProofs.PreFrames
import LoanrProofs.VaultFrame
import LoanrProofs.PayoutFrame
import LoanrProofs.OpenPos
import LoanrProofs.Pin

namespace Loanr.Proofs.ShareKeep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Accrue Loanr.Proofs.WriteOffFrame
open Loanr.Proofs.LiquidatePost Loanr.Proofs.VaultFrame Loanr.Proofs.PreFrames
open Loanr.Proofs.PayoutFrame
open Loanr.Proofs.OpenPos
open Loanr.Proofs.Pin

/-- The four share fields of a market and a position: total shares of each reserve, and the
    position's shares in each reserve. -/
def ShareFieldsSame (market pos : AccountView) (s s' : SvmState) : Prop :=
  ∀ b : UInt8, (b = 0 ∨ b = 1) →
    s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) =
      s.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_SHARES))) ∧
    s'.readU64 (pos + (ABI.accDataOffset + posSharesOff b)) =
      s.readU64 (pos + (ABI.accDataOffset + posSharesOff b))

/-- One read through the Repay chain: the five sub-steps each leave it alone. -/
theorem repay_keep_q {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (hM : market.toNat + 500 < 2 ^ 64)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat)
    (hD8 : (pos + (ABI.accDataOffset + posDebtOff a)).toNat + 8 ≤ 2 ^ 64)
    (hS8 : (pos + (ABI.accDataOffset + posSnapOff a)).toNat + 8 ≤ 2 ^ 64)
    (hB8 : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat + 8 ≤ 2 ^ 64)
    (hC8 : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat + 8 ≤ 2 ^ 64)
    (q : UInt64) (hq : s.stackSp.toNat ≤ q.toNat) (hq16 : q.toNat + 16 ≤ 2 ^ 64)
    (hqL : ACC_MEM_LO.toNat ≤ q.toNat)
    (aD : Apart (pos + (ABI.accDataOffset + posDebtOff a)) q)
    (aS : Apart (pos + (ABI.accDataOffset + posSnapOff a)) q)
    (aB : Apart (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) q)
    (aC : Apart (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) q)
    (tS : q.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ q.toNat)
    (tD : q.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ q.toNat)
    (x1 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q)
    (x2 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q)
    (x3 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q)
    (x4 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q)
    (x5 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q)
    (x6 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q)
    (x7 : Apart (market + (ABI.accDataOffset + M_LAST_TS)) q) :
    s'.readU64 q = s.readU64 q := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eO := openOrCheck_false_state hO
  rw [eO] at hR
  have FR := refreshDebt_fr (by have := FA.1; have := FN.1; omega) hD8 hS8 hR
  have TF := (transfer_in_facts hPre hT).2
  unfold Apart at aD aB aC
  rw [hs, rd_wr_ne _ _ _ _ hC8 (by omega) aC, rd_wr_ne _ _ _ _ hB8 (by omega) aB,
    rd_wr_ne _ _ _ _ hD8 (by omega) aD, TF q hqL (by omega) tS tD,
    FR.2.2 q (by have := FA.2.1; have := FN.2.1; omega) hq16 (by unfold Apart; omega) aS,
    FA.2.2 q (by have := FN.2.1; omega) hq16 x1 x2 x3 x4 x5 x6 x7]
  exact FN.2.2 q hq hq16

set_option maxHeartbeats 4000000 in
theorem repay_keep_mkt {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat)
    (dn bn : Nat)
    (eD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat = pos.toNat + dn)
    (eS : (pos + (ABI.accDataOffset + posSnapOff a)).toNat = pos.toNat + (dn + 8))
    (eB : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat = market.toNat + bn)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (bn - 8))
    (hdn : dn = 176 ∨ dn = 192) (hbn : bn = 216 ∨ bn = 264)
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
    s'.readU64 q = s.readU64 q :=
  repay_keep_q hN hA hO hR hT hs hM hPre hsp (by rw [eD]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eS]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eB]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) q (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eD]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eS]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eB]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega)

set_option maxHeartbeats 4000000 in
theorem repay_keep_pos {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat)
    (dn bn : Nat)
    (eD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat = pos.toNat + dn)
    (eS : (pos + (ABI.accDataOffset + posSnapOff a)).toNat = pos.toNat + (dn + 8))
    (eB : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat = market.toNat + bn)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (bn - 8))
    (hdn : dn = 176 ∨ dn = 192) (hbn : bn = 216 ∨ bn = 264)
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
    s'.readU64 q = s.readU64 q :=
  repay_keep_q hN hA hO hR hT hs hM hPre hsp (by rw [eD]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eS]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eB]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) q (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eD]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eS]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eB]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eD eS eB eC y1 y2 y3 y4 y5 y6 y7; omega)

set_option maxHeartbeats 4000000 in
/-- Repay, after the peel: both reserves' total shares and the position's shares in both
    reserves are the same at the end as at entry. -/
theorem repay_tail {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat) :
    ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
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
  constructor
  rotate_left
  · rcases ha with rfl | rfl
    · exact (repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).trans (front_magic_false hN hA hO hM hP hPM hsp hspP)
    · exact (repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).trans (front_magic_false hN hA hO hM hP hPM hsp hspP)
  intro b hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4,
        repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5⟩
  · exact ⟨repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4,
        repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5⟩
  · exact ⟨repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4,
        repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5⟩
  · exact ⟨repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4,
        repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5⟩

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem repay_keys {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat) :
    KeysSame s s' market := by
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
  · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4
  · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK1. Every successful Repay leaves the share fields alone: both reserves' total shares
    and the position's shares in both reserves are the same at the end as at entry, through
    the clock read, interest update, position check, debt refresh, token transfer and the
    three debt/borrows/cash writes. Assumptions: asset 0 or 1, market and position 500+
    bytes apart and above ACC_MEM_LO and the entry stack pointer, both token accounts 500+
    bytes from both, the SPL transfer preconditions, and 128+ bytes of stack. -/
theorem handleRepay_shares_same_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      (ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC) ∧ KeysSame s s' market) := by
  unfold handleRepay at h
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
  obtain ⟨⟨⟩, u4, hR, h⟩ := hn
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  dsimp only at h
  replace h := (SvmPeel.bind_require_ok h).2
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, t, hT, h⟩ := hn
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨v, t3, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, u4, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP =>
    ⟨repay_tail hN hA hO hR hT hs ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP, repay_keys hN hA hO hR hT hs ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP⟩⟩

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem repay_links {market pos tokProg src mint dst auth owner : AccountView} {progId : Ptr}
    {a dec : UInt8} {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 t s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hR : refreshDebt market pos a u3 = .ok () u4)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec u4 = .ok () t)
    (hs : s' = ((t.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hPre : TransferInPre u4 tokProg src mint dst auth)
    (hsp : 128 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat)
    (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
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
    · exact repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5
    · exact repay_keep_pos hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5
  have KM : readPubkey s' (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) := by
    refine pk_frame (fun j hj => ?_)
    have ej := key_addr8 hM j hj
    have dj := key_dom hj
    rcases ha with rfl | rfl
    · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4
    · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4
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
    · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 176 216 p_posDebtOff_0 p_posSnapOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4
    · exact repay_keep_mkt hN hA hO hR hT hs hM hP hPM hPre hsp 192 264 p_posDebtOff_1 p_posSnapOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4
  · rw [PM, KM, ← F1, ← F2]
    exact LK

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK1. Every successful Repay leaves the share fields alone: both reserves' total shares
    and the position's shares in both reserves are the same at the end as at entry, through
    the clock read, interest update, position check, debt refresh, token transfer and the
    three debt/borrows/cash writes. Assumptions: asset 0 or 1, market and position 500+
    bytes apart and above ACC_MEM_LO and the entry stack pointer, both token accounts 500+
    bytes from both, the SPL transfer preconditions, and 128+ bytes of stack. -/
theorem handleRepay_links_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧ s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      (s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market))) := by
  unfold handleRepay at h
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
  obtain ⟨⟨⟩, u4, hR, h⟩ := hn
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  dsimp only at h
  replace h := (SvmPeel.bind_require_ok h).2
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, t, hT, h⟩ := hn
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨v, t3, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  exact ⟨_, _, _, _, _, _, _, _, u4, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, checkMarket_magic0 (by assumption), fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP =>
    repay_links hN hA hO hR hT hs ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspM hspP⟩

theorem handleRepay_shares_same {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (u4 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, -, H⟩ := handleRepay_shares_same_pin h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, u4, fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 => (H x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).1⟩

set_option maxHeartbeats 4000000 in
/-- One read through the Borrow chain: each sub-step leaves it alone. -/
theorem borrow_keep_q {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hM : market.toNat + 500 < 2 ^ 64)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD8 : (pos + (ABI.accDataOffset + posDebtOff a)).toNat + 8 ≤ 2 ^ 64)
    (hB8 : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat + 8 ≤ 2 ^ 64)
    (hC8 : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat + 8 ≤ 2 ^ 64)
    (hD08 : (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS08 : (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hD18 : (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (hS18 : (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))).toNat + 8 ≤ 2 ^ 64)
    (q : UInt64) (hq : s.stackSp.toNat ≤ q.toNat) (hq16 : q.toNat + 16 ≤ 2 ^ 64)
    (hqL : ACC_MEM_LO.toNat ≤ q.toNat)
    (aD : Apart (pos + (ABI.accDataOffset + posDebtOff a)) q)
    (aB : Apart (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) q)
    (aC : Apart (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) q)
    (aD0 : Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q)
    (aS0 : Apart (pos + (ABI.accDataOffset + posSnapOff (0:UInt8))) q)
    (aD1 : Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q)
    (aS1 : Apart (pos + (ABI.accDataOffset + posSnapOff (1:UInt8))) q)
    (tS : q.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ q.toNat)
    (tD : q.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ q.toNat)
    (x1 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX))) q)
    (x2 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q)
    (x3 : Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q)
    (x4 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX))) q)
    (x5 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q)
    (x6 : Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q)
    (x7 : Apart (market + (ABI.accDataOffset + M_LAST_TS)) q) :
    s'.readU64 q = s.readU64 q := by
  have FN := unixNow_fr (by omega) hN
  have FA := accrueAll_fr hM (by have := FN.1; omega) hA
  have eO := openOrCheck_false_state hO
  have eW := pure_state hOw
  rw [eW, eO] at hR0
  have F0 := refreshDebt_fr (by have := FA.1; have := FN.1; omega) hD08 hS08 hR0
  have F1 := refreshDebt_fr (by have := F0.1; have := FA.1; have := FN.1; omega) hD18 hS18 hR1
  have hS6a : s.stackSp.toNat - 120 ≤ u6.stackSp.toNat := by
    have := F1.1; have := F0.1; have := FA.1; have := FN.1; omega
  have hS6b : u6.stackSp.toNat ≤ s.stackSp.toNat := by
    have := F1.2.1; have := F0.2.1; have := FA.2.1; have := FN.2.1; omega
  unfold Apart at aD aB aC
  rw [payout_read hRW hT hPre (by simp only [writeU64_stackSp]; omega)
      (by simp only [writeU64_stackSp]; omega) q hqL hq16 tS tD,
    rd_wr_ne _ _ _ _ hC8 (by omega) aC, rd_wr_ne _ _ _ _ hB8 (by omega) aB,
    rd_wr_ne _ _ _ _ hD8 (by omega) aD,
    F1.2.2 q (by have := F0.2.1; have := FA.2.1; have := FN.2.1; omega) hq16 aD1 aS1,
    F0.2.2 q (by have := FA.2.1; have := FN.2.1; omega) hq16 aD0 aS0,
    FA.2.2 q (by have := FN.2.1; omega) hq16 x1 x2 x3 x4 x5 x6 x7]
  exact FN.2.2 q hq hq16

set_option maxHeartbeats 4000000 in
theorem borrow_keep_mkt {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (dn bn : Nat)
    (eD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat = pos.toNat + dn)
    (eB : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat = market.toNat + bn)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (bn - 8))
    (hdn : dn = 176 ∨ dn = 192) (hbn : bn = 216 ∨ bn = 264)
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
    s'.readU64 q = s.readU64 q :=
  borrow_keep_q hN hA hO hOw hR0 hR1 hRW hT hPre hM hsp hspHi (by rw [eD]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eB]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) q (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eD]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eB]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)

set_option maxHeartbeats 4000000 in
theorem borrow_keep_pos {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (dn bn : Nat)
    (eD : (pos + (ABI.accDataOffset + posDebtOff a)).toNat = pos.toNat + dn)
    (eB : (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))).toNat = market.toNat + bn)
    (eC : (market + (ABI.accDataOffset + (reserveOff a + R_CASH))).toNat = market.toNat + (bn - 8))
    (hdn : dn = 176 ∨ dn = 192) (hbn : bn = 216 ∨ bn = 264)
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
    s'.readU64 q = s.readU64 q :=
  borrow_keep_q hN hA hO hOw hR0 hR1 hRW hT hPre hM hsp hspHi (by rw [eD]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eB]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [eC]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by rw [z4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) q (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eD]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eB]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [eC]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [z4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y1]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y2]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y3]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y4]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y5]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y6]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega) (by unfold Apart; rw [y7]; clear eD eB eC z1 z2 z3 z4 y1 y2 y3 y4 y5 y6 y7; omega)

set_option maxHeartbeats 4000000 in
theorem borrow_tail {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hspM : s.stackSp.toNat ≤ market.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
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
  constructor
  rotate_left
  · rcases ha with rfl | rfl
    · exact (borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).trans (front_magic_false hN hA hO hM hP hPM (by omega) hspP)
    · exact (borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) p_mg hPL hspP h2 h5).trans (front_magic_false hN hA hO hM hP hPM (by omega) hspP)
  intro b hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4,
        borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5⟩
  · exact ⟨borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4,
        borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5⟩
  · exact ⟨borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 232 (by decide) m_R_SHARES_0 hML hspM h1 h4,
        borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 160 (by decide) p_posSharesOff_0 hPL hspP h2 h5⟩
  · exact ⟨borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 280 (by decide) m_R_SHARES_1 hML hspM h1 h4,
        borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 168 (by decide) p_posSharesOff_1 hPL hspP h2 h5⟩

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem borrow_keys {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hspM : s.stackSp.toNat ≤ market.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    KeysSame s s' market := by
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
  · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4
  · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T q n (Or.inr (Or.inr (Or.inl hn))) hq hML hspM h1 h4


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK2. Every successful Borrow leaves the share fields alone: both reserves' total shares
    and the position's shares in both reserves are the same at the end as at entry, through
    the clock read, interest update, position and owner checks, both debt refreshes, the
    debt/borrows/cash writes, the borrow-limit check and the signed transfer out.
    Assumptions: asset 0 or 1, market and position 500+ bytes apart and above ACC_MEM_LO and
    the entry stack pointer, vault and user token account 500+ bytes from both, the SPL
    transfer preconditions (TransferPre), and 700+ bytes of stack below STACK_MEM_HI. -/
theorem handleBorrow_shares_same_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      700 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      (ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC) ∧ KeysSame s s' market) := by
  unfold handleBorrow at h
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
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨_, s2, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, s2, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspHi hspM hspP =>
    ⟨borrow_tail hN hA hO hOw hR0 hR1 hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspHi hspM hspP, borrow_keys hN hA hO hOw hR0 hR1 hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspHi hspM hspP⟩⟩

set_option maxHeartbeats 4000000 in
/-- The market's two stored vault keys are unchanged. -/
theorem borrow_links {market pos pS pU tokProg src mint dst pda owner : AccountView} {progId : Ptr}
    {a dec bump : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr}
    {amt now v1 v2 v3 : UInt64} {s u1 u2 u3 u4 u5 u6 s2 s' : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId false u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u5)
    (hR1 : refreshDebt market pos 1 u5 = .ok () u6)
    (hRW : requireWithinBorrowLimit market pos pS pU now
      (((u6.writeU64 (pos + (ABI.accDataOffset + posDebtOff a)) v1).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))) v2).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) v3) = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (h1 : src.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ src.toNat)
    (h2 : src.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ src.toNat)
    (h4 : dst.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dst.toNat)
    (h5 : dst.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ dst.toNat)
    (hsp : 700 ≤ s.stackSp.toNat) (hspHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hspM : s.stackSp.toNat ≤ market.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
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
    · exact borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5
    · exact borrow_keep_pos hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (128 + j.toNat) dj ej hPL hspP h2 h5
  have KM : readPubkey s' (AccountView.keyPtr market) = readPubkey s (AccountView.keyPtr market) := by
    refine pk_frame (fun j hj => ?_)
    have ej := key_addr8 hM j hj
    have dj := key_dom hj
    rcases ha with rfl | rfl
    · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4
    · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ (8 + j.toNat) dj ej hML hspM h1 h4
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
    · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 176 216 p_posDebtOff_0 m_R_BORROWS_0 m_R_CASH_0 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4
    · exact borrow_keep_mkt hN hA hO hOw hR0 hR1 hRW hT hPre hM hP hPM hsp hspHi 192 264 p_posDebtOff_1 m_R_BORROWS_1 m_R_CASH_1 (by decide) (by decide) p_posDebtOff_0 p_posSnapOff_0 p_posDebtOff_1 p_posSnapOff_1 m_R_INDEX_0 m_R_BORROWS_0 m_R_RESERVES_0 m_R_INDEX_1 m_R_BORROWS_1 m_R_RESERVES_1 m_T _ 88 (by decide) m_mg hML hspM h1 h4
  · rw [PM, KM, ← F1, ← F2]
    exact LK

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- SK2. Every successful Borrow leaves the share fields alone: both reserves' total shares
    and the position's shares in both reserves are the same at the end as at entry, through
    the clock read, interest update, position and owner checks, both debt refreshes, the
    debt/borrows/cash writes, the borrow-limit check and the signed transfer out.
    Assumptions: asset 0 or 1, market and position 500+ bytes apart and above ACC_MEM_LO and
    the entry stack pointer, vault and user token account 500+ bytes from both, the SPL
    transfer preconditions (TransferPre), and 700+ bytes of stack below STACK_MEM_HI. -/
theorem handleBorrow_links_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok auth mint : AccountView) (a : UInt8) (s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧ s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      700 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      (s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s (AccountView.dataPtr pos + P_MARKET) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market))) := by
  unfold handleBorrow at h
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
  unfold rd wr AccountView.writeDataU64 AccountView.readDataU64 at h
  try dsimp only at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  replace h := SvmPeel.bind_rawLoadU64_ok h
  replace h := (SvmPeel.bind_require_ok h).2
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨_, s2, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, s2, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, checkMarket_magic0 (by assumption), fun ha hM hP hPM hML hPL h1 h2 h4 h5 hPre hsp hspHi hspM hspP =>
    borrow_links hN hA hO hOw hR0 hR1 hRW h hPre ha hM hP hPM hML hPL h1 h2 h4 h5 hsp hspHi hspM hspP⟩

theorem handleBorrow_shares_same {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault userTok : AccountView) (a : UInt8) (s2 : SvmState),
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferPre s2 tokenProg vault userTok →
      700 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      ShareFieldsSame market pos s s' ∧ s'.readU64 (pos + (ABI.accDataOffset + P_MAGIC)) = POS_MAGIC := by
  obtain ⟨market, pos, tokenProg, vault, userTok, -, -, a, s2, -, H⟩ := handleBorrow_shares_same_pin h
  exact ⟨market, pos, tokenProg, vault, userTok, a, s2, fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => (H x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).1⟩

end Loanr.Proofs.ShareKeep
