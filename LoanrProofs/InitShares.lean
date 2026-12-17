/-
  loanr proofs, part 52: the Init assumption "no position for that market already holds shares".
  Per handler: every position a handler touches ends the instruction with its stored market key
  equal to the key of the market account it was used with, and the market's magic is unchanged
  (so it stays MARKET_MAGIC, not 0). With an abstract run argument this gives: at any Init, no
  position whose stored market key is that market's key holds shares.
-/
import LoanrProofs.Joint
import LoanrProofs.LiqLinks

namespace Loanr.Proofs.InitShares
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink
open Loanr.Proofs.VaultRun Loanr.Proofs.SolvencyGoals
open Loanr.Proofs.GlobalShares Loanr.Proofs.ShareKeep Loanr.Proofs.InitOnce


set_option maxHeartbeats 4000000 in
/-- IS-D. Deposit: the market's magic is unchanged, and at exit the position's stored market
    key equals the market account's key (the position was opened with it, or checked against it). -/
theorem dep_links {market pos tokenProg userTok mint vault user : AccountView} {progId : Ptr} {a : UInt8}
    {amount total shares now v : UInt64} {s s' m s0 t u1 u2 u3 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market user progId true u2 = .ok () u3)
    (hOw : requireOwner pos user u3 = .ok () m)
    (hfr : 8 ≤ m.stackSp.toNat → ∀ p : UInt64, m.stackSp.toNat ≤ p.toNat → p.toNat + 16 ≤ 2 ^ 64 →
        s0.readU64 p = m.readU64 p)
    (hT : tokenTransferChecked tokenProg userTok mint vault user amount (decimals a) s0 = .ok () t)
    (hs : s' = ((t.writeU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH)))
        (t.readU64 (market + (ABI.accDataOffset + (reserveOff a + R_CASH))) + amount)).writeU64
        (market + (ABI.accDataOffset + (reserveOff a + R_SHARES))) (total + shares)).writeU64
        (pos + (ABI.accDataOffset + posSharesOff a)) v)
    (ha : a = 0 ∨ a = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hdisj : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat) (hPL : ACC_MEM_LO.toNat ≤ pos.toNat)
    (hVM : vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat)
    (hVP : vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat)
    (hUM : userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat)
    (hUP : userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat)
    (hPre : TransferInPre s0 tokenProg userTok mint vault user)
    (hsp : 200 ≤ s.stackSp.toNat) (hspM : s.stackSp.toNat ≤ market.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market) := by
  have PRE := dep_pre hN hA hO hOw hM hP hdisj (by omega) hspM hspP
  have hsp8 : 8 ≤ m.stackSp.toNat := by have := PRE.1; omega
  have hmM : m.stackSp.toNat ≤ market.toNat := by have := PRE.2.1; omega
  have hmP : m.stackSp.toNat ≤ pos.toNat := by have := PRE.2.1; omega
  have TF2 := (transfer_in_facts hPre hT).2
  have LK := openOrCheck_link hP hM hdisj hO
  have hTC := openOrCheck_true_cases hP hO
  have eW := pure_state hOw
  subst eW
  have post : ∀ q : UInt64, m.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → ACC_MEM_LO.toNat ≤ q.toNat →
      (q.toNat + 8 ≤ userTok.toNat ∨ userTok.toNat + 253 ≤ q.toNat) →
      (q.toNat + 8 ≤ vault.toNat ∨ vault.toNat + 253 ≤ q.toNat) →
      (q.toNat + 8 ≤ market.toNat + 208 ∨ market.toNat + 296 ≤ q.toNat) →
      (q.toNat + 8 ≤ pos.toNat + 160 ∨ pos.toNat + 176 ≤ q.toNat) →
      s'.readU64 q = m.readU64 q := by
    intro q hq hq16 hqL tS tD xM xP
    rcases ha with rfl | rfl
    · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
      have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
      rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by omega) (by rw [hQ]; omega),
        rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by omega) (by rw [hS]; omega),
        rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by omega) (by rw [hC]; omega),
        TF2 q hqL (by omega) tS tD, hfr hsp8 q hq hq16]
    · have hC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
      have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
      rw [hs, rd_wr_ne _ _ _ _ (by rw [hQ]; omega) (by omega) (by rw [hQ]; omega),
        rd_wr_ne _ _ _ _ (by rw [hS]; omega) (by omega) (by rw [hS]; omega),
        rd_wr_ne _ _ _ _ (by rw [hC]; omega) (by omega) (by rw [hC]; omega),
        TF2 q hqL (by omega) tS tD, hfr hsp8 q hq hq16]
  have eMg := addr_eq market (ABI.accDataOffset + M_MAGIC) 88 (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · rw [post _ (by rw [eMg]; omega) (by rw [eMg]; omega) (by rw [eMg]; omega) (by rw [eMg]; omega)
      (by rw [eMg]; omega) (by rw [eMg]; omega) (by rw [eMg]; omega)]
    have e2 := front_q hN hA hM (by omega) (market + (ABI.accDataOffset + M_MAGIC)) (by rw [eMg]; omega)
      (by rw [eMg]; omega) (by rw [eMg]; omega)
    rcases hTC with e | ⟨-, -, -, -, fr⟩
    · rw [e]; exact e2
    · rw [fr _ (by rw [eMg]; omega) (by rw [eMg]; omega)]; exact e2
  · have F1 : readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey m (AccountView.dataPtr pos + P_MARKET) :=
      pk_frame (fun j hj => by
        have ej := pm_addr hP j hj
        exact post _ (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega)
          (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega))
    have F2 : readPubkey s' (AccountView.keyPtr market) = readPubkey m (AccountView.keyPtr market) :=
      pk_frame (fun j hj => by
        have ej := key_addr8 hM j hj
        exact post _ (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega)
          (by rw [ej]; omega) (by rw [ej]; omega) (by rw [ej]; omega))
    rw [F1, F2]; exact LK

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IS-D pinned: for every successful Deposit, on the pinned accounts, the market magic is
    unchanged and the position's stored market key equals the market's key at exit. -/
theorem handleDeposit_links_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      (s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ∧
      readPubkey s' (AccountView.dataPtr pos + P_MARKET) = readPubkey s' (AccountView.keyPtr market))) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t,
    now, u1, u2, u3, hPin, hN, hA, hO, hOw, htot, hfr, hT, n1, n2, n3, hs⟩ := handleDeposit_share_link_pre_pin h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, s0, hPin, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hUP hPre hsp hspM hspP
  exact dep_links hN hA hO hOw hfr hT hs ha hM hP hdisj hML hPL hVM hVP hUM hUP hPre hsp hspM hspP

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IS-D0. A successful Deposit passed checkMarket on its first account: magic MARKET_MAGIC. -/
theorem handleDeposit_market_magic {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ market : AccountView, Cur s a0 market ∧
      s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC := by
  unfold handleDeposit at h
  svm_peel_all h
  exact ⟨_, by assumption, checkMarket_magic0 (by assumption)⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IS-L0. A successful Liquidate passed checkMarket on its first account: magic MARKET_MAGIC. -/
theorem handleLiquidate_market_magic {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ market : AccountView, Cur s a0 market ∧
      s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC := by
  unfold handleLiquidate at h
  svm_peel_all h
  exact ⟨_, by assumption, checkMarket_magic0 (by assumption)⟩


/-- IS-RUN. Run argument for the Init assumption, over any account model. Step i goes from
    state i to state i+1. mag i k: magic of the market whose key is k; shr i p: a share field
    of position p; mk i p: the market key stored in position p. Hypotheses: no position holds
    shares at the start; a market's magic never goes from nonzero back to 0 (Init needs magic 0
    at entry, IO3; the five other handlers keep it, IS-R/B/W/D/L); and when a position holds
    shares after a step, either the step left its shares and stored key alone (untouched), or
    its stored key names a market whose magic is nonzero after the step (every touched
    position: IS-R/B/W/D/L link plus checkMarket at entry). Conclusion: a position with shares
    always points at an initialized market. -/
theorem shares_point_to_live_market {P K : Type} (mag : Nat → K → UInt64) (shr : Nat → P → UInt64)
    (mk : Nat → P → K)
    (h0 : ∀ p, shr 0 p = 0)
    (keepM : ∀ i k, mag i k ≠ 0 → mag (i + 1) k ≠ 0)
    (touch : ∀ i p, shr (i + 1) p ≠ 0 →
      (shr (i + 1) p = shr i p ∧ mk (i + 1) p = mk i p) ∨ mag (i + 1) (mk (i + 1) p) ≠ 0) :
    ∀ i p, shr i p ≠ 0 → mag i (mk i p) ≠ 0 := by
  intro i
  induction i with
  | zero => intro p hp; exact absurd (h0 p) hp
  | succ i ih =>
    intro p hp
    rcases touch i p hp with ⟨e1, e2⟩ | h
    · rw [e2]; exact keepM i _ (ih p (by rw [← e1]; exact hp))
    · exact h

/-- IS-INIT (OutZero at Init). Under the IS-RUN hypotheses: at any step where a market with key
    k still has magic 0 (which is what InitMarket requires at entry, IO3 handleInit_fresh), no
    position whose stored market key is k holds shares. -/
theorem no_shares_at_init {P K : Type} (mag : Nat → K → UInt64) (shr : Nat → P → UInt64)
    (mk : Nat → P → K)
    (h0 : ∀ p, shr 0 p = 0)
    (keepM : ∀ i k, mag i k ≠ 0 → mag (i + 1) k ≠ 0)
    (touch : ∀ i p, shr (i + 1) p ≠ 0 →
      (shr (i + 1) p = shr i p ∧ mk (i + 1) p = mk i p) ∨ mag (i + 1) (mk (i + 1) p) ≠ 0)
    (i : Nat) (k : K) (hk : mag i k = 0) : ∀ p, mk i p = k → shr i p = 0 := by
  intro p hp
  cases Decidable.em (shr i p = 0) with
  | inl h => exact h
  | inr hne =>
    have := shares_point_to_live_market mag shr mk h0 keepM touch i p hne
    rw [hp] at this
    exact absurd hk this

/-- IS-T. The touched-position half of IS-RUN's hypothesis, for one handler step: if the
    market's magic at entry is MARKET_MAGIC (checkMarket), is unchanged by the step, and the
    position's stored key equals the market's key at exit, then the position points at a
    market with nonzero magic at exit. -/
theorem touched_live {s s' : SvmState} {market : AccountView} {p : UInt64}
    (hmag : s.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = MARKET_MAGIC)
    (hkeep : s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) = s.readU64 (market + (ABI.accDataOffset + M_MAGIC))) :
    s'.readU64 (market + (ABI.accDataOffset + M_MAGIC)) ≠ 0 := by
  rw [hkeep, hmag]; exact market_magic_ne_zero

end Loanr.Proofs.InitShares
