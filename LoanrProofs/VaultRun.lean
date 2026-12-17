/-
  loanr proofs, part 40: vault = cash from entry to exit for every token-moving handler, and
  the run-level vault = cash statement built from those steps.
-/
import LoanrProofs.ShareKeepD
import LoanrProofs.VaultDeposit
import LoanrProofs.VaultRepay
import LoanrProofs.VaultBorrow
import LoanrProofs.VaultWithdraw
import LoanrProofs.VaultLiquidate
import LoanrProofs.ShareLiqEntry
import LoanrProofs.KeyLink
import LoanrProofs.Pin

namespace Loanr.Proofs.VaultRun
open Loanr.Proofs.Pin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.Deposit Loanr.Proofs.SolvencySource
open Loanr.Proofs.Accrue Loanr.Proofs.VaultFrame Loanr.Proofs.LiquidatePost
open Loanr.Proofs.PreFrames Loanr.Proofs.OpenPos Loanr.Proofs.WriteOffFrame Loanr.Proofs.ShareKeepD
open Loanr.Proofs.Repay Loanr.Proofs.Borrow Loanr.Proofs.GateFrame Loanr.Proofs.PayoutFrame
open Loanr.Proofs.BorrowFinal Loanr.Proofs.VaultBorrow Loanr.Proofs.Withdraw Loanr.Proofs.WithdrawFinal
open Loanr.Proofs.LiquidateFinal Loanr.Proofs.Liquidate Loanr.Proofs.ShareLiqEntry Loanr.Proofs.VaultKey Loanr.Proofs.KeyLink

/-- An 8-byte read of the market that the interest update never writes (it writes index,
    borrows and protocol reserve of both reserves and the timestamp). Both cash fields are here. -/
abbrev SafeM (market : AccountView) (q : UInt64) : Prop :=
  q.toNat + 8 ≤ market.toNat + 104 ∨ (market.toNat + 112 ≤ q.toNat ∧ q.toNat + 8 ≤ market.toNat + 216) ∨
  (market.toNat + 248 ≤ q.toNat ∧ q.toNat + 8 ≤ market.toNat + 264) ∨ market.toNat + 296 ≤ q.toNat

/-- Outside the position's 128 data bytes. -/
abbrev OutP (pos : AccountView) (q : UInt64) : Prop :=
  q.toNat + 8 ≤ pos.toNat + 88 ∨ pos.toNat + 216 ≤ q.toNat

/-- A step that changes no 8-byte read satisfying P at or above its entry stack pointer and
    moves the stack pointer down by at most k. -/
def SF (P : UInt64 → Prop) (s s' : SvmState) (k : Nat) : Prop :=
  s.stackSp.toNat - k ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → P q → s'.readU64 q = s.readU64 q

theorem SF.refl (P : UInt64 → Prop) (s : SvmState) : SF P s s 0 :=
  ⟨by omega, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem SF.trans {P : UInt64 → Prop} {s s1 s2 : SvmState} {k1 k2 : Nat}
    (h1 : SF P s s1 k1) (h2 : SF P s1 s2 k2) : SF P s s2 (k1 + k2) :=
  ⟨by have := h1.1; have := h2.1; omega, by have := h1.2.1; have := h2.2.1; omega,
   fun q hq hq16 hP => by
    rw [h2.2.2 q (by have := h1.2.1; omega) hq16 hP, h1.2.2 q hq hq16 hP]⟩

theorem SF.of_Fr {P : UInt64 → Prop} {s s' : SvmState} {k : Nat} (h : Fr s s' k) : SF P s s' k :=
  ⟨h.1, h.2.1, fun q hq hq16 _ => h.2.2 q hq hq16⟩

theorem SF.of_eq {P : UInt64 → Prop} {s s' : SvmState} (h : s' = s) : SF P s s' 0 := by
  rw [h]; exact SF.refl P s

theorem SF.mono {P : UInt64 → Prop} {s s' : SvmState} {k k' : Nat} (h : SF P s s' k) (hk : k ≤ k') :
    SF P s s' k' := ⟨by have := h.1; omega, h.2.1, h.2.2⟩

set_option maxHeartbeats 4000000 in
theorem accrue_SF {P : UInt64 → Prop} {market : AccountView} {now : UInt64} {s s' : SvmState}
    (hM : market.toNat + 500 < 2 ^ 64) (hsp : 64 ≤ s.stackSp.toNat)
    (hPm : ∀ q, P q → SafeM market q)
    (h : accrueAll market now s = .ok () s') : SF P s s' 64 := by
  have F := accrueAll_fr hM hsp h
  have y1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_INDEX)) 240 (by decide) (by omega)
  have y2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have y3 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have y4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_INDEX)) 288 (by decide) (by omega)
  have y5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have y6 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have y7 := addr_eq market (ABI.accDataOffset + M_LAST_TS) 104 (by decide) (by omega)
  refine ⟨F.1, F.2.1, fun q hq hq16 hP => ?_⟩
  have hs := hPm q hP
  exact F.2.2 q hq hq16 (by unfold Apart; rw [y1]; omega) (by unfold Apart; rw [y2]; omega)
    (by unfold Apart; rw [y3]; omega) (by unfold Apart; rw [y4]; omega) (by unfold Apart; rw [y5]; omega)
    (by unfold Apart; rw [y6]; omega) (by unfold Apart; rw [y7]; omega)

set_option maxHeartbeats 4000000 in
theorem refresh_SF {P : UInt64 → Prop} {market pos : AccountView} {a : UInt8} {s s' : SvmState}
    (ha : a = 0 ∨ a = 1) (hP : pos.toNat + 500 < 2 ^ 64) (hsp : 8 ≤ s.stackSp.toNat)
    (hPp : ∀ q, P q → OutP pos q)
    (h : refreshDebt market pos a s = .ok () s') : SF P s s' 8 := by
  rcases ha with rfl | rfl
  · have hd := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have hn := addr_eq pos (ABI.accDataOffset + posSnapOff (0:UInt8)) 184 (by decide) (by omega)
    have F := refreshDebt_fr hsp (by rw [hd]; omega) (by rw [hn]; omega) h
    exact ⟨F.1, F.2.1, fun q hq hq16 hq' => by
      have := hPp q hq'
      exact F.2.2 q hq hq16 (by unfold Apart; rw [hd]; omega) (by unfold Apart; rw [hn]; omega)⟩
  · have hd := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have hn := addr_eq pos (ABI.accDataOffset + posSnapOff (1:UInt8)) 200 (by decide) (by omega)
    have F := refreshDebt_fr hsp (by rw [hd]; omega) (by rw [hn]; omega) h
    exact ⟨F.1, F.2.1, fun q hq hq16 hq' => by
      have := hPp q hq'
      exact F.2.2 q hq hq16 (by unfold Apart; rw [hd]; omega) (by unfold Apart; rw [hn]; omega)⟩

theorem open_true_SF {P : UInt64 → Prop} {pos market owner : AccountView} {progId : Ptr} {s s' : SvmState}
    (hP : pos.toNat + 500 < 2 ^ 64) (hPp : ∀ q, P q → OutP pos q)
    (h : openOrCheckPosition pos market owner progId true s = .ok () s') : SF P s s' 0 := by
  rcases openOrCheck_true_cases hP h with e | ⟨-, esp, -, -, fr⟩
  · exact SF.of_eq e
  · exact ⟨by rw [esp]; omega, by rw [esp]; omega, fun q _ hq16 hq' => fr q (hPp q hq') (by omega)⟩

/-- The front of Deposit (clock, interest update, position check that may open, owner check)
    changes no read that is outside the interest fields and the position's data. -/
theorem dep_front_SF {market pos owner : AccountView} {progId : Ptr} {now : UInt64}
    {s u1 u2 u3 m : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO : openOrCheckPosition pos market owner progId true u2 = .ok () u3)
    (hOw : requireOwner pos owner u3 = .ok () m)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hsp : 128 ≤ s.stackSp.toNat) :
    SF (fun q => SafeM market q ∧ OutP pos q) s m 104 := by
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have FO := open_true_SF (P := fun q => SafeM market q ∧ OutP pos q) hP (fun q hq => hq.2) hO
  have eW := pure_state hOw
  subst eW
  exact (FN.trans (FA.trans FO)).mono (by omega)


/-! ### Helpers for solvency gap 2 (added Dec 15 2026): the position's data length and the
    token accounts' mints, so the other asset's vault can be shown to be a different account. -/

set_option maxHeartbeats 4000000 in
/-- A successful position check reads data length POS_SIZE on the state it ran on. -/
theorem openOrCheck_len {pos market owner : AccountView} {progId : Ptr} {may : Bool} {s s' : SvmState}
    (h : openOrCheckPosition pos market owner progId may s = .ok () s') :
    s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE := by
  unfold openOrCheckPosition rd AccountView.readDataU64 at h
  svm_peel_all h
  assumption

/-- The position's data length after the clock read and interest update is its length at entry. -/
theorem front_pos_len {market pos : AccountView} {now : UInt64} {s u1 u2 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hL : u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hdisj : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hsp : 128 ≤ s.stackSp.toNat) (hspP : s.stackSp.toNat ≤ pos.toNat) :
    s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE := by
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have e80 : (pos + ABI.accDataLenOffset).toNat = pos.toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  rw [← (FN.trans FA).2.2 _ (by rw [e80]; omega) (by rw [e80]; omega)
    ⟨by unfold SafeM; rw [e80]; omega, by unfold OutP; rw [e80]; omega⟩]
  exact hL

/-- A user-signed transferChecked leaves both token accounts holding the same mint. -/
theorem transfer_in_mint {tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s0 t : SvmState}
    (hPre : TransferInPre s0 tokProg src mint dst auth)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec s0 = .ok () t) :
    splMint t src = splMint t dst := by
  obtain ⟨_, _, hPol, hHand, hSpLo, hSpHi, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hDistinct, hSlotsDisj⟩ := hPre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, m1, m2, -⟩ := SplTokenSpecs.tokenTransferChecked_general_ok hPol hHand
    hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hDistinct hSlotsDisj hT
  rw [m1, m2]

/-- A PDA-signed transferChecked leaves both token accounts holding the same mint. -/
theorem transfer_out_mint {tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {seed : Ptr} {bump : UInt8} {s0 t : SvmState}
    (hPre : TransferOutPre s0 tokProg src mint dst auth seed)
    (hT : tokenTransferCheckedSigned tokProg src mint dst auth amt dec tag seed bump s0 = .ok () t) :
    splMint t src = splMint t dst := by
  obtain ⟨_, _, hPol, hHand, hSpLo, hSpHi, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, m1, m2, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
    hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hSeedLo hSeedNW hDistinct hSlotsDisj hT
  rw [m1, m2]

/-- An 8-byte write away from a token account's mint bytes leaves its mint unchanged. -/
theorem splMint_wr (s : SvmState) (X p v : UInt64) (hX : X.toNat + 200 < 2 ^ 64) (hp : p.toNat + 8 < 2 ^ 64)
    (hd : p.toNat + 8 ≤ X.toNat + 88 ∨ X.toNat + 120 ≤ p.toNat) :
    splMint (s.writeU64 p v) X = splMint s X := by
  have hD : (AccountView.dataPtr X).toNat = X.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have e0 : (AccountView.dataPtr X + SPL_TOKEN_MINT_OFF).toNat = X.toNat + 88 := by
    rw [u64_add_toNat_noWrap (by rw [hD]; have : SPL_TOKEN_MINT_OFF.toNat = 0 := rfl; omega), hD]; rfl
  unfold splMint
  exact readPubkey_eq_of_mem_agree (by rw [e0]; omega) (fun x hx => by
    unfold inSpanNat at hx; rw [e0] at hx
    exact mem_writeU64_outside_nat _ _ _ _ hp (by omega))

set_option maxHeartbeats 8000000 in
/-- VE1 (Deposit, entry to exit). Every successful Deposit, from the entry state s to the
    final state s': the reserve's tracked cash and the vault's SPL balance both grow by exactly
    amount, and the other reserve's tracked cash is unchanged. Hypotheses: as VD1, plus 200+
    bytes of stack at entry and the stack pointer at or below the market, position and vault. -/
theorem handleDeposit_vault_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      (Chain6 s a0 market pos mint vault userTok tokenProg ∧ user = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + amount.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
        splMint s' userTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, total, shares, m, s0, t,
    now, u1, u2, u3, hPin, hK, hN, hA, hO, hOw, -, hfr, hT, n1, n2, n3, hs⟩ := handleDeposit_share_link_key h
  refine ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre hsp hspM hspP hspV
  have hVNW5 : vault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  have FR := dep_front_SF hN hA hO hOw hM hP (by omega)
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      s0.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => by
    rw [hfr (by have := FR.1; omega) q (by have := FR.2.1; omega) hq16, FR.2.2 q hq hq16 ⟨h1, h2⟩]
  have TF := transfer_in_facts hPre hT
  have hPL : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA (openOrCheck_len hO) hM hP hdisj (by omega) hspP
  have hUV : (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      splMint s' userTok = splMint s' vault := by
    intro hUP
    have hU2 : userTok.toNat + 200 < 2 ^ 64 := by
      obtain ⟨_, _, -, -, -, -, -, -, -, -, hSrcNW, -⟩ := hPre; omega
    have mm := transfer_in_mint hPre hT
    rcases ha with rfl | rfl
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega)]
      exact mm
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega)]
      exact mm
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have pV : s0.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  rcases ha with rfl | rfl
  · have hC := c0
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 72 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have eC1 := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w1 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k1, eC, p0], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPL, hUV⟩
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · unfold fld; rw [w1, eC1, p1]
  · have hC := c1
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := deposit_core t _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 80 amount total shares
      (by omega) (by omega) (by omega) (by omega) (by omega) hC hS hQ n1 n2 n3
    obtain ⟨k1, -, -⟩ := core
    rw [← hs] at k1
    have eC := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have eC0 := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w0 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k1, eC, p1], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPL, hUV⟩
    rcases hb with rfl | rfl
    · unfold fld; rw [w0, eC0, p0]
    · exact absurd rfl hne

theorem handleDeposit_vault_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + amount.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
        splMint s' userTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, -, H⟩ := handleDeposit_vault_entry_pin h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, H⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- VR2' (Repay linked, with its front kept): the clock, interest update and debt refresh
    from the entry state s to u4 (the position check does not change state), then VR's
    transfer-and-writes tail. -/
theorem handleRepay_linked_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (req debt now : UInt64)
      (u1 u2 u4 t : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault payerTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      refreshDebt market pos a u2 = .ok () u4 ∧
      u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      let pay := if req ≥ debt then debt else req
      tokenTransferChecked tokenProg payerTok mint vault payer pay (decimals a) u4 = .ok () t ∧
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (debt - pay)
      let t2 := t1.writeU64 B (satSub (t1.readU64 B) pay)
      (t2.readU64 C).toNat + pay.toNat < 2 ^ 64 ∧
      s' = t2.writeU64 C (t2.readU64 C + pay) := by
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
  have hOL := openOrCheck_len hO
  have e3 := openOrCheck_false_state hO
  subst e3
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
  obtain ⟨hno, hv, -, ht3⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp hc
  subst hv ht3
  have hs := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  subst hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, t, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl, rfl⟩, cta_key (by assumption) (by assumption), hN, hA, hR, hOL, hT, hno, rfl⟩

set_option maxHeartbeats 8000000 in
/-- VE2 (Repay, entry to exit). Every successful Repay, from entry state s to final state s':
    with pay = min(requested, debt), the reserve's tracked cash and the vault's SPL balance both
    grow by exactly pay, and the other reserve's tracked cash is unchanged. Hypotheses: as VR1
    (transfer preconditions at the transfer state u4), plus 128+ bytes of stack at entry and the
    stack pointer at or below the market, position and vault. -/
theorem handleRepay_vault_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      (Chain6 s a0 market pos mint vault payerTok tokenProg ∧ payer = a0 ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + pay.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + pay.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
        splMint s' payerTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, req, debt, now, u1, u2, u4, t,
    hPin, hK, hN, hA, hR, hOL, hT, hno, hs⟩ := handleRepay_linked_pre h
  refine ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, (if req ≥ debt then debt else req), u4, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hVP hUM hPre hsp hspM hspP hspV
  generalize hpay : (if req ≥ debt then debt else req) = pay at hT hno hs ⊢
  have hVNW5 : vault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have FRf := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) ha hP
    (by have := FN.1; have := FA.1; omega) (fun q hq => hq.2) hR
  have FR := FN.trans (FA.trans FRf)
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      u4.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => FR.2.2 q hq hq16 ⟨h1, h2⟩
  have TF := transfer_in_facts hPre hT
  have hPLen : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA hOL hM hP hdisj (by omega) hspP
  have hUV : (payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
      splMint s' payerTok = splMint s' vault := by
    intro hUP
    have hU2 : payerTok.toNat + 200 < 2 ^ 64 := by
      obtain ⟨_, _, -, -, -, -, -, -, -, -, hSrcNW, -⟩ := hPre; omega
    have mm := transfer_in_mint hPre hT
    rcases ha with rfl | rfl
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega)]
      exact mm
    · have c := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
      have q := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have p := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
      rw [hs, splMint_wr _ _ _ _ hU2 (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ hU2 (by rw [p]; omega) (by rw [p]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [c]; omega) (by rw [c]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [q]; omega) (by rw [q]; omega),
        splMint_wr _ _ _ _ (by omega) (by rw [p]; omega) (by rw [p]; omega)]
      exact mm
  have hVb := TF.1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have pV : u4.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have eC0 := TF.2 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
  have eC1 := TF.2 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega)
      (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hR0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 120 88 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        c0 hB hR0 hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w1 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k3, eC0, p0], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPLen, hUV⟩
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · unfold fld; rw [w1, eC1, p1]
  · have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hR1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have core := repay_core t
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)))
        (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)))
        (pos + (ABI.accDataOffset + posDebtOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) 168 104 (debt - pay) pay (by omega) (by omega) (by omega) (by omega) (by omega)
        c1 hB hR1 hD hno
    obtain ⟨-, -, k3, -⟩ := core
    rw [← hs] at k3
    have v1 : s'.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w0 : s'.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      rw [TF.2 Wp (by omega) (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; rw [k3, eC1, p1], by rw [v1, hVb, pV], fun b hb hne => ?_, hWF, hPLen, hUV⟩
    rcases hb with rfl | rfl
    · unfold fld; rw [w0, eC0, p0]
    · exact absurd rfl hne

theorem handleRepay_vault_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      fld s' market a R_CASH = fld s market a R_CASH + pay.toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat + pay.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      ((payerTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ payerTok.toNat) →
        splMint s' payerTok = splMint s' vault)) := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, -, H⟩ := handleRepay_vault_entry_pin h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, H⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- B4' (Borrow linked, with its front kept): clock, interest update and both debt refreshes
    from entry state s to t (position and owner checks do not change state), then B4's tail. -/
theorem handleBorrow_linked_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8)
      (now amount : UInt64) (bump : UInt8) (u1 u2 u5 t s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      refreshDebt market pos 0 u2 = .ok () u5 ∧ refreshDebt market pos 1 u5 = .ok () t ∧
      let D := pos + (ABI.accDataOffset + posDebtOff a)
      let B := market + (ABI.accDataOffset + (reserveOff a + R_BORROWS))
      let C := market + (ABI.accDataOffset + (reserveOff a + R_CASH))
      let t1 := t.writeU64 D (t.readU64 D + amount)
      let t2 := t1.writeU64 B (t1.readU64 B + amount)
      amount ≤ t.readU64 C ∧
      (t.readU64 D).toNat + amount.toNat < 2 ^ 64 ∧
      (t1.readU64 B).toNat + amount.toNat < 2 ^ 64 ∧
      s1 = t2.writeU64 C (t.readU64 C - amount) ∧
      requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s2 = .ok () s' := by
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
  have hOL := openOrCheck_len hO
  have e3 := openOrCheck_false_state hO
  subst e3
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u4, hOw, h⟩ := hn
  have e4 := pure_state hOw
  subst e4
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
  obtain ⟨hle, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n1, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨n2, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  replace h := SvmPeel.bind_rawStoreU64_ok h
  obtain ⟨_, s2, hRW, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, -, h⟩ := bind_pureM_ok h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, cta_key (by assumption) (by assumption), hN, hA, hOL, hR0, hR1,
    of_decide_eq_true hle, n1, n2, rfl, hRW, h⟩

set_option maxHeartbeats 8000000 in
/-- VE3 (Borrow, entry to exit). Every successful Borrow, from entry state s to final state s':
    amount <= the reserve's tracked cash at entry, tracked cash drops by exactly amount, the
    vault's SPL balance at entry is at least amount and drops by exactly amount, and the other
    reserve's tracked cash is unchanged. Hypotheses: as VB1, plus 128+ bytes of stack at entry
    and the stack pointer at or below the market, position and vault. -/
theorem handleBorrow_vault_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, _, _, tokenProg, vault, mint, userTok, auth, a, _, amount, _, u1, u2, u5, t, s1, s2,
    hPin, hK, hN, hA, hOL, hR0, hR1, hle, n1, n2, hs, hRW, hT⟩ := handleBorrow_linked_pre h
  refine ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hUM hVP hUP hSp hSpHi hPre hsp hspM hspP hspV
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have F0 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inl rfl) hP
    (by have := FN.1; have := FA.1; omega) (fun q hq => hq.2) hR0
  have F1 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inr rfl) hP
    (by have := FN.1; have := FA.1; have := F0.1; omega) (fun q hq => hq.2) hR1
  have FR := FN.trans (FA.trans (F0.trans F1))
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      t.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => FR.2.2 q hq hq16 ⟨h1, h2⟩
  obtain ⟨progId, hCpi, hPol, hHand, hSpLo2, hSpHi2, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  have hTP : TransferPre s2 tokenProg vault userTok :=
    ⟨progId, hCpi, hPol, hHand, hTokLo, by omega, hTokId, ⟨hSrcLo, by omega⟩, ⟨hDstLo, by omega⟩⟩
  have hPLen : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA hOL hM hP hdisj (by omega) hspP
  obtain ⟨-, -, -, -, hAmt, -, hVb, -, -, -, -, -, mS, mD, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
    hSpLo2 hSpHi2 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hSeedLo hSeedNW hDistinct hSlotsDisj hT
  unfold splBalance at hAmt hVb ⊢
  generalize hVp : AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hAmt hVb ⊢
  have hVD : (AccountView.dataPtr vault).toNat = vault.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hVA : Vp.toNat = vault.toNat + 152 := by
    rw [← hVp, u64_add_toNat_noWrap (by rw [hVD]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega), hVD]; rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have G := requireWithinBorrowLimit_fr (by omega) hRW
  have v2 : s2.readU64 Vp = s1.readU64 Vp := G.2.2 Vp (by omega) (by omega)
  have pV : t.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have eC0 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  have eC1 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 120 88 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) c0 hB hR hD hle n1 n2
    obtain ⟨-, -, k3, -⟩ := core
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w1 : s1.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    rw [v2, v1, pV] at hAmt hVb
    have hle' := UInt64.le_iff_toNat_le.mp hle
    rw [p0] at hle'
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega), hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; exact hle', by unfold fld; rw [eC0, hs, k3, p0], hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · exact absurd rfl hne
      · unfold fld; rw [eC1, w1, p1]
  · have hD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have hB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have hR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have core := borrow_core t _ _ _ _ (market.toNat + 88) (pos.toNat + 88) 168 104 amount
        (by omega) (by omega) (by omega) (by omega) (by omega) c1 hB hR hD hle n1 n2
    obtain ⟨-, -, k3, -⟩ := core
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    have w0 : s1.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        t.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
    rw [v2, v1, pV] at hAmt hVb
    have hle' := UInt64.le_iff_toNat_le.mp hle
    rw [p1] at hle'
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega), hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega), rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (by omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨by unfold fld; exact hle', by unfold fld; rw [eC1, hs, k3, p1], hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · unfold fld; rw [eC0, w0, p0]
      · exact absurd rfl hne

theorem handleBorrow_vault_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, -, H⟩ := handleBorrow_vault_entry_pin h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, H⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- WD' (Withdraw linked, with its front kept): clock, interest update and both debt refreshes
    from entry state s to u6 (position and owner checks do not change state), then takeShares,
    the borrow-limit check and the signed transfer out. -/
theorem handleWithdraw_linked_pre {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos pS pU tokenProg vault mint userTok auth : AccountView) (a : UInt8) (req now amount : UInt64)
      (bump : UInt8) (u1 u2 u5 u6 s2 s3 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧
      unixNow s = .ok now u1 ∧ accrueAll market now u1 = .ok () u2 ∧
      u2.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      refreshDebt market pos 0 u2 = .ok () u5 ∧ refreshDebt market pos 1 u5 = .ok () u6 ∧
      takeShares market pos a req u6 = .ok amount s2 ∧
      requireWithinBorrowLimit market pos pS pU now s2 = .ok () s3 ∧
      tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
        AUTH_TAG (AccountView.keyPtr market) bump s3 = .ok () s' := by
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
  have hOL := openOrCheck_len hO
  have e3 := openOrCheck_false_state hO
  subst e3
  have hn := (bind_ok_iff _ _ _ _ _).mp h
  clear h
  obtain ⟨⟨⟩, u4, hOw, h⟩ := hn
  have e4 := pure_state hOw
  subst e4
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
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, rfl⟩, cta_key (by assumption) (by assumption), hN, hA, hOL, hR0, hR1, hTS, hRW, h⟩

set_option maxHeartbeats 8000000 in
/-- VE4 (Withdraw, entry to exit). Every successful Withdraw, from entry state s to final
    state s': amount <= tracked cash at entry, tracked cash drops by exactly amount, the vault's
    SPL balance at entry is at least amount and drops by exactly amount, and the other reserve's
    tracked cash is unchanged. Hypotheses: as VW1 (with takeShares' state tied to the entry
    state), plus 128+ bytes of stack at entry and the stack pointer at or below the market,
    position, vault and STACK_MEM_HI. -/
theorem handleWithdraw_vault_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      (Chain7 s a0 market pos auth mint vault userTok tokenProg ∧ a = s.readU8 (ix + 1)) ∧
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, _, _, tokenProg, vault, mint, userTok, auth, a, req, _, amount, _, u1, u2, u5, u6, s2, s3,
    hPin, hK, hN, hA, hOL, hR0, hR1, hTS, hRW, hT⟩ := handleWithdraw_linked_pre h
  refine ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hPin, hK, ?_⟩
  intro ha hM hP hdisj hML hPL hVM hUM hVP hUP hSp hSpHi hPre hsp hspM hspP hspV hspH
  have FN : SF (fun q => SafeM market q ∧ OutP pos q) s u1 40 := SF.of_Fr (unixNow_fr (by omega) hN)
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q) hM (by have := FN.1; omega)
    (fun q hq => hq.1) hA
  have F0 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inl rfl) hP
    (by have := FN.1; have := FA.1; omega) (fun q hq => hq.2) hR0
  have F1 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q) (Or.inr rfl) hP
    (by have := FN.1; have := FA.1; have := F0.1; omega) (fun q hq => hq.2) hR1
  have FR := FN.trans (FA.trans (F0.trans F1))
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      u6.readU64 q = s.readU64 q := fun q hq hq16 h1 h2 => FR.2.2 q hq hq16 ⟨h1, h2⟩
  have h8 : 8 ≤ u6.stackSp.toNat := by have := FR.1; omega
  have hspM6 : u6.stackSp.toNat ≤ market.toNat := by have := FR.2.1; omega
  have hsp6 : u6.stackSp.toNat ≤ s.stackSp.toNat := FR.2.1
  obtain ⟨progId, hCpi, hPol, hHand, hSpLo2, hSpHi2, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hSeedLo, hSeedNW, hDistinct, hSlotsDisj⟩ := hPre
  have hTP : TransferPre s3 tokenProg vault userTok :=
    ⟨progId, hCpi, hPol, hHand, hTokLo, by omega, hTokId, ⟨hSrcLo, by omega⟩, ⟨hDstLo, by omega⟩⟩
  have hPLen : s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE :=
    front_pos_len hN hA hOL hM hP hdisj (by omega) hspP
  obtain ⟨-, -, -, -, hAmt, -, hVb, -, -, -, -, -, mS, mD, -⟩ := SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHand
    hSpLo2 hSpHi2 hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hSeedLo hSeedNW hDistinct hSlotsDisj hT
  have hVNW : vault.toNat + 160 < 2 ^ 64 := by omega
  unfold splBalance at hAmt hVb ⊢
  have hVA := vault_addr vault hVNW
  generalize AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF = Vp at hAmt hVb hVA ⊢
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have G := requireWithinBorrowLimit_fr (by omega) hRW
  have v3 : s3.readU64 Vp = s2.readU64 Vp := G.2.2 Vp (by omega) (by omega)
  have pV : u6.readU64 Vp = s.readU64 Vp := pre Vp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have eC0 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  have eC1 := payout_read hRW hT hTP hSp hSpHi (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)))
      (by omega) (by omega) (by omega) (by omega)
  rcases ha with rfl | rfl
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inl rfl) hM hP hdisj h8 hspM6 hTS
    have v2 : s2.readU64 Vp = u6.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX c0 hVA hVM.symm (by decide) (by decide))
    have w1 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) =
        u6.readU64 (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) :=
      takeShares_frame h8 hTS _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Apart; rw [hQ, c1]; omega) (by unfold Apart; rw [hS, c1]; omega) (by unfold Apart; rw [c0, c1]; omega)
    have hc : fld s' market (0:UInt8) R_CASH = fld u6 market (0:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC0]
    rw [v3, v2, pV] at hAmt hVb
    have e0 : fld u6 market (0:UInt8) R_CASH = fld s market (0:UInt8) R_CASH := by unfold fld; rw [p0]
    rw [e0] at hc hAmtC
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega),
        takeShares_frame h8 hTS Wp (by omega) (by omega) (by omega) (by omega) (by omega)
          (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨hAmtC, hc, hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · exact absurd rfl hne
      · unfold fld; rw [eC1, w1, p1]
  · have hQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have hS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    obtain ⟨_, -, -, -, -, hAmtC, -, -, -, hC2, -, -⟩ := takeShares_end_state (Or.inr rfl) hM hP hdisj h8 hspM6 hTS
    have v2 : s2.readU64 Vp = u6.readU64 Vp :=
      takeShares_frame h8 hTS Vp (by omega) (by omega) (by omega) (by omega) (by omega)
        (apX hQ hVA hVP.symm (by decide) (by decide)) (apX hS hVA hVM.symm (by decide) (by decide))
        (apX c1 hVA hVM.symm (by decide) (by decide))
    have w0 : s2.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) =
        u6.readU64 (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) :=
      takeShares_frame h8 hTS _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold Apart; rw [hQ, c0]; omega) (by unfold Apart; rw [hS, c0]; omega) (by unfold Apart; rw [c1, c0]; omega)
    have hc : fld s' market (1:UInt8) R_CASH = fld u6 market (1:UInt8) R_CASH - amount.toNat := by
      rw [← hC2]; unfold fld; rw [eC1]
    rw [v3, v2, pV] at hAmt hVb
    have e1 : fld u6 market (1:UInt8) R_CASH = fld s market (1:UInt8) R_CASH := by unfold fld; rw [p1]
    rw [e1] at hc hAmtC
    have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W := by
      intro W hWL hWN hWs hW0 hW1 hW2 hW3
      unfold splBalance
      have hWA := vault_addr W (by omega)
      generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
      rw [payout_read hRW hT hTP hSp hSpHi Wp (by omega) (by omega) (by omega) (by omega),
        takeShares_frame h8 hTS Wp (by omega) (by omega) (by omega) (by omega) (by omega)
          (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)]
      exact pre Wp (by omega) (by omega) (by unfold SafeM; omega) (by unfold OutP; omega)
    refine ⟨hAmtC, hc, hAmt, ?_, fun b hb hne => ?_, hWF, hPLen, by rw [mS, mD]⟩
    · rw [hVb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmt)]
    · rcases hb with rfl | rfl
      · unfold fld; rw [eC0, w0, p0]
      · exact absurd rfl hne

theorem handleWithdraw_vault_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      amount.toNat ≤ fld s market a R_CASH ∧
      fld s' market a R_CASH = fld s market a R_CASH - amount.toNat ∧
      amount.toNat ≤ (splBalance s vault).toNat ∧
      (splBalance s' vault).toNat = (splBalance s vault).toNat - amount.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' userTok = splMint s' vault) := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, -, H⟩ := handleWithdraw_vault_entry_pin h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, H⟩

set_option maxHeartbeats 8000000 in
/-- VL1's argument as a lemma about Liquidate's bookkeeping tail (from the state t where the
    bookkeeping starts), so it can be joined to Liquidate's front. Same proof as VL1. -/
theorem liq_vault_tail {market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView} {da ca : UInt8}
    {repayReq debt held sw : UInt64} {t s1 s2 s' : SvmState}
    (H :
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
      writeOffIfEmpty market pos s1 = .ok () s2)
    (hT : tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s') :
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
      fld s' market da R_CASH = fld t market da R_CASH + repayReq.toNat ∧
      (splBalance s' dVault).toNat = (splBalance t dVault).toNat + repayReq.toNat ∧
      (fld t market da R_CASH ≤ (splBalance t dVault).toNat →
        fld s' market da R_CASH ≤ (splBalance s' dVault).toNat ∧
        (splBalance s' dVault).toNat - fld s' market da R_CASH =
          (splBalance t dVault).toNat - fld t market da R_CASH) := by
  obtain ⟨n1, n2, hs, hW⟩ := H
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
  have post := fun q hq hq16 hs hd hw => liq_post_read hM hP hW hPre hT q hq hq16 hs hd hw
  have hVNW : dVault.toNat + 160 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVb := (transfer_in_facts hPre hT).1
  unfold splBalance at hVb ⊢
  have hVA := vault_addr dVault hVNW
  generalize AccountView.dataPtr dVault + SPL_TOKEN_AMOUNT_OFF = Vp at hVb hVA ⊢
  have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have v2 : s2.readU64 Vp = s1.readU64 Vp := by
    rcases writeOffIfEmpty_cases hW with ⟨-, rfl⟩ | ⟨-, -, u, hw0, hw1⟩
    · rfl
    · rw [writeOffDebt_frame hw1 Vp (by omega) (by omega) (by omega) (by omega)
          (apX aW1R hVA h4.symm (by decide) (by decide)) (apX aW1B hVA h4.symm (by decide) (by decide))
          (apX aW1D hVA h5.symm (by decide) (by decide)),
        writeOffDebt_frame hw0 Vp (by omega) (by omega) (by omega) (by omega)
          (apX aW0R hVA h4.symm (by decide) (by decide)) (apX aW0B hVA h4.symm (by decide) (by decide))
          (apX aW0D hVA h5.symm (by decide) (by decide))]
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 120 88 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (0:UInt8) R_CASH = fld t market (0:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 120 168 88 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (0:UInt8) R_CASH = fld t market (0:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES)) 232 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (0:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (0:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 120 104 72
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (1:UInt8) R_CASH = fld t market (1:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩
  · have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aC := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have aR := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aS := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES)) 280 (by decide) (by omega)
    have aQ := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have aL := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
    have core := liq_core t (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_SHARES))) (pos + (ABI.accDataOffset + posSharesOff (1:UInt8))) (liqPos + (ABI.accDataOffset + posSharesOff (1:UInt8)))
        (market.toNat + 88) (pos.toNat + 88) (liqPos.toNat + 88) 168 168 104 80
        debt repayReq held (if sw ≤ held then sw else held)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) aD aB aC aR aS aQ aL n1 n2
    obtain ⟨k1, k2, k3, -, -, k6, -⟩ := core
    rw [← hs] at k1 k2 k3 k6
    have eC := post (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH))) (by omega) (by omega) (tokA aC h1 (by decide)) (tokA aC h4 (by decide))
      (Or.inr ⟨apS aW0R aC (by decide),
        apS aW0B aC (by decide),
        apX aW0D aC hPM (by decide) (by decide),
        apS aW1R aC (by decide),
        apS aW1B aC (by decide),
        apX aW1D aC hPM (by decide) (by decide)⟩)
    have v1 : s1.readU64 Vp = t.readU64 Vp := by
      rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aL hVA h6.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aQ hVA h5.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aC hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aB hVA h4.symm (by decide) (by decide)),
        rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD hVA h5.symm (by decide) (by decide))]
    have hc : fld s' market (1:UInt8) R_CASH = fld t market (1:UInt8) R_CASH + repayReq.toNat := by
      unfold fld; rw [eC]; exact k3
    have hv : (s'.readU64 Vp).toNat = (t.readU64 Vp).toNat + repayReq.toNat := by rw [hVb, v2, v1]
    refine ⟨hc, hv, fun hle => ⟨by omega, by omega⟩⟩

set_option maxHeartbeats 8000000 in
/-- Liquidate's bookkeeping tail leaves the other reserve's tracked cash alone. -/
theorem liq_other_cash {market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView} {da ca : UInt8}
    {repayReq debt held sw : UInt64} {t s1 s2 s' : SvmState}
    (H :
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
      writeOffIfEmpty market pos s1 = .ok () s2)
    (hT : tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s')
    (hda : da = 0 ∨ da = 1) (hca : ca = 0 ∨ ca = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hPM : pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat)
    (hLM : liqPos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqPos.toNat)
    (hML : ACC_MEM_LO.toNat ≤ market.toNat)
    (h1 : liqDTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ liqDTok.toNat)
    (h4 : dVault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ dVault.toNat)
    (hPre : TransferInPre s2 tokenProg liqDTok dMint dVault liq)
    (b : UInt8) (hb : b = 0 ∨ b = 1) (hne : b ≠ da) :
    s'.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_CASH))) =
      t.readU64 (market + (ABI.accDataOffset + (reserveOff b + R_CASH))) := by
  obtain ⟨-, -, hs, hW⟩ := H
  have aQ : (pos + (ABI.accDataOffset + posSharesOff ca)).toNat = pos.toNat + 160 ∨
      (pos + (ABI.accDataOffset + posSharesOff ca)).toNat = pos.toNat + 168 := by
    rcases hca with rfl | rfl
    · exact Or.inl (addr_eq pos _ 160 (by decide) (by omega))
    · exact Or.inr (addr_eq pos _ 168 (by decide) (by omega))
  have aL : (liqPos + (ABI.accDataOffset + posSharesOff ca)).toNat = liqPos.toNat + 160 ∨
      (liqPos + (ABI.accDataOffset + posSharesOff ca)).toNat = liqPos.toNat + 168 := by
    rcases hca with rfl | rfl
    · exact Or.inl (addr_eq liqPos _ 160 (by decide) (by omega))
    · exact Or.inr (addr_eq liqPos _ 168 (by decide) (by omega))
  clear hca
  rcases hda with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  ·
    have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have cD := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    have cB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    rw [liq_post_read hM hP hW hPre hT _ (by omega) (by omega) (tokA cB h1 (by decide)) (tokA cB h4 (by decide))
      (Or.inr ⟨apS aW0R cB (by decide), apS aW0B cB (by decide), apX aW0D cB hPM (by decide) (by decide),
        apS aW1R cB (by decide), apS aW1B cB (by decide), apX aW1D cB hPM (by decide) (by decide)⟩)]
    rw [hs]
    rw [rd_wr_ne _ _ _ _ (by rcases aL with e | e <;> rw [e] <;> omega) (by omega) (by rw [cB]; rcases aL with e | e <;> rw [e] <;> omega),
      rd_wr_ne _ _ _ _ (by rcases aQ with e | e <;> rw [e] <;> omega) (by omega) (by rw [cB]; rcases aQ with e | e <;> rw [e] <;> omega),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apS cD cB (by decide)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apS aB cB (by decide)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD cB hPM (by decide) (by decide))]
  ·
    have aD := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have aB := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
    have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
    have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
    have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
    have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
    have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
    have cD := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
    have cB := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
    rw [liq_post_read hM hP hW hPre hT _ (by omega) (by omega) (tokA cB h1 (by decide)) (tokA cB h4 (by decide))
      (Or.inr ⟨apS aW0R cB (by decide), apS aW0B cB (by decide), apX aW0D cB hPM (by decide) (by decide),
        apS aW1R cB (by decide), apS aW1B cB (by decide), apX aW1D cB hPM (by decide) (by decide)⟩)]
    rw [hs]
    rw [rd_wr_ne _ _ _ _ (by rcases aL with e | e <;> rw [e] <;> omega) (by omega) (by rw [cB]; rcases aL with e | e <;> rw [e] <;> omega),
      rd_wr_ne _ _ _ _ (by rcases aQ with e | e <;> rw [e] <;> omega) (by omega) (by rw [cB]; rcases aQ with e | e <;> rw [e] <;> omega),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apS cD cB (by decide)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apS aB cB (by decide)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (apX aD cB hPM (by decide) (by decide))]
  · exact absurd rfl hne

/-- Liquidate's front (clock, interest update, position checks, owner check, three debt
    refreshes, liquidation check) changes no read outside the interest fields and both
    positions' data. -/
theorem liq_front_SF {market pos liqPos owner pS pU : AccountView} {progId : Ptr} {ca : UInt8} {now : UInt64}
    {pp : UInt64 × UInt64} {s u1 u2 u4 u6 u7 u8 m0 : SvmState}
    (hN : unixNow s = .ok now u1) (hA : accrueAll market now u1 = .ok () u2)
    (hO2 : openOrCheckPosition liqPos market owner progId true u2 = .ok () u4)
    (hR0 : refreshDebt market pos 0 u4 = .ok () u6) (hR1 : refreshDebt market pos 1 u6 = .ok () u7)
    (hR2 : refreshDebt market liqPos ca u7 = .ok () u8)
    (hLq : requireLiquidatable market pos pS pU now u8 = .ok pp m0)
    (hca : ca = 0 ∨ ca = 1) (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hL : liqPos.toNat + 500 < 2 ^ 64) (hsp : 400 ≤ s.stackSp.toNat) :
    SF (fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) s m0 224 := by
  have FN : SF (fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) s u1 40 :=
    SF.of_Fr (unixNow_fr (by omega) hN)
  have k1 := FN.1
  have FA := accrue_SF (P := fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) hM (by omega)
    (fun q hq => hq.1) hA
  have k2 := FA.1
  have FO := open_true_SF (P := fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) hL
    (fun q hq => hq.2.2) hO2
  have k3 := FO.1
  have F0 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) (Or.inl rfl) hP
    (by omega) (fun q hq => hq.2.1) hR0
  have k4 := F0.1
  have F1 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) (Or.inr rfl) hP
    (by omega) (fun q hq => hq.2.1) hR1
  have k5 := F1.1
  have F2 := refresh_SF (P := fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) hca hL
    (by omega) (fun q hq => hq.2.2) hR2
  have k6 := F2.1
  have FL : SF (fun q => SafeM market q ∧ OutP pos q ∧ OutP liqPos q) u8 m0 96 :=
    SF.of_Fr (requireLiquidatable_fr (by omega) hLq)
  exact (FN.trans (FA.trans (FO.trans (F0.trans (F1.trans (F2.trans FL)))))).mono (by omega)


set_option maxHeartbeats 4000000 in
/-- Liquidate's tail (the share/debt writes, the write-off, and the repay transfer) leaves the
    SPL balance of every token account W that sits apart from the instruction's accounts unchanged. -/
theorem liq_third_tail {market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView} {da ca : UInt8}
    {repayReq debt held sw : UInt64} {t s1 s2 s' : SvmState}
    (H :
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
      writeOffIfEmpty market pos s1 = .ok () s2)
    (hT : tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da) s2 = .ok () s')
    (hda : da = 0 ∨ da = 1) (hca : ca = 0 ∨ ca = 1)
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64) (hL : liqPos.toNat + 500 < 2 ^ 64)
    (hPre : TransferInPre s2 tokenProg liqDTok dMint dVault liq) :
    ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
      (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
      (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
      splBalance s' W = splBalance t W := by
  obtain ⟨n1, n2, hs, hW⟩ := H
  intro W hWL hWN hW0 hW1 hW2 hW3 hW4
  unfold splBalance
  have hWA := vault_addr W (by omega)
  generalize AccountView.dataPtr W + SPL_TOKEN_AMOUNT_OFF = Wp at hWA ⊢
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  rw [(transfer_in_facts hPre hT).2 Wp (by omega) (by omega) (by omega) (by omega)]
  have aW0R := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
  have aW0B := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
  have aW0D := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
  have aW1R := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
  have aW1B := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
  have aW1D := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
  have v2 : s2.readU64 Wp = s1.readU64 Wp := by
    rcases writeOffIfEmpty_cases hW with ⟨-, rfl⟩ | ⟨-, -, u, hw0, hw1⟩
    · rfl
    · rw [writeOffDebt_frame hw1 Wp (by omega) (by omega) (by omega) (by omega) (by first | omega | (unfold Apart; omega)) (by first | omega | (unfold Apart; omega)) (by first | omega | (unfold Apart; omega)),
        writeOffDebt_frame hw0 Wp (by omega) (by omega) (by omega) (by omega) (by first | omega | (unfold Apart; omega)) (by first | omega | (unfold Apart; omega)) (by first | omega | (unfold Apart; omega))]
  rw [v2]
  have aC0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have aC1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have aQ0 := addr_eq pos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have aQ1 := addr_eq pos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  have aL0 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (0:UInt8)) 160 (by decide) (by omega)
  have aL1 := addr_eq liqPos (ABI.accDataOffset + posSharesOff (1:UInt8)) 168 (by decide) (by omega)
  clear v2 hW hPre hT n1 n2
  rcases hda with rfl | rfl <;> rcases hca with rfl | rfl <;>
    rw [hs, rd_wr_ne _ _ _ _ (by omega) (by omega) (by first | omega | (unfold Apart; omega)), rd_wr_ne _ _ _ _ (by omega) (by omega) (by first | omega | (unfold Apart; omega)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (by first | omega | (unfold Apart; omega)), rd_wr_ne _ _ _ _ (by omega) (by omega) (by first | omega | (unfold Apart; omega)),
      rd_wr_ne _ _ _ _ (by omega) (by omega) (by first | omega | (unfold Apart; omega))]

set_option maxHeartbeats 8000000 in
/-- VE5 (Liquidate, entry to exit). Every successful Liquidate, from entry state s to final
    state s': the repaid reserve's tracked cash and its vault's SPL balance both grow by exactly
    repayReq (whether or not the position is left empty and written off), and the other
    reserve's tracked cash is unchanged. Hypotheses: as VL1, plus 400+ bytes of stack at entry
    and the stack pointer at or below the market, both positions and the vault. -/
theorem handleLiquidate_vault_entry_pin {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      (Chain7 s a0 market pos liqPos dMint dVault liqDTok tokenProg ∧ liq = a0 ∧ da = s.readU8 (ix + 1) ∧ ca = s.readU8 (ix + 2)) ∧
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      fld s' market da R_CASH = fld s market da R_CASH + repayReq.toNat ∧
      (splBalance s' dVault).toNat = (splBalance s dVault).toNat + repayReq.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      s.readU64 (liqPos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' liqDTok = splMint s' dVault) := by
  obtain ⟨market, pos, liqPos, da, ca, repayReq, debt, held, sw, t, s1, s2, m0, now, u1, u2, u3, u4, u5,
    u6, u7, u8, owner, pS, pU, pp, hN, hA, hO1, hO2, hOw, hR0, hR1, hR2, hLq, n1, n2, hs, hW,
    ⟨tokenProg, liqDTok, dMint, dVault, liq, hPin, hK, hT⟩, hX⟩ := handleLiquidate_math_key h
  refine ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hPin, hK, ?_⟩
  intro hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre hsp hspM hspP hspL hspV
  have TL := liq_vault_tail ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPM hLM hLP hML hPL hLL h1 h2 h3 h4 h5 h6 hPre
  have TW := liq_third_tail ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPre
  have OC := liq_other_cash ⟨n1, n2, hs, hW⟩ hT hda hca hM hP hL hPM hLM hML h1 h4 hPre
  have hUV := transfer_in_mint hPre hT
  have hPLen := front_pos_len hN hA (openOrCheck_len hO1) hM hP hPM (by omega) hspP
  have e3 := openOrCheck_false_state hO1
  subst e3
  have e5 := pure_state hOw
  subst e5
  have hQLen := front_pos_len hN hA (openOrCheck_len hO2) hM hL hLM (by omega) hspL
  have FR := liq_front_SF hN hA hO2 hR0 hR1 hR2 hLq hca hM hP hL hsp
  have m1 := FR.1
  have m2 := FR.2.1
  obtain ⟨rdT, -⟩ := hX hda hca hM hP (by omega) (by omega) (by omega)
  clear hX hN hA hO2 hR0 hR1 hR2 hLq n1 n2 hs hW hT
  have pre : ∀ q : UInt64, s.stackSp.toNat ≤ q.toNat → q.toNat + 16 ≤ 2 ^ 64 → SafeM market q → OutP pos q →
      OutP liqPos q → t.readU64 q = s.readU64 q := fun q hq hq16 a1 a2 a3 => by
    rw [rdT q (by omega) hq16, FR.2.2 q hq hq16 ⟨a1, a2, a3⟩]
  have hVNW5 : dVault.toNat + 500 < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hDstNW, -⟩ := hPre; omega
  have hVA := vault_addr dVault (by omega)
  have pV : (splBalance t dVault).toNat = (splBalance s dVault).toNat := by
    unfold splBalance
    rw [pre _ (by rw [hVA]; omega) (by rw [hVA]; omega) (by unfold SafeM; rw [hVA]; omega)
      (by unfold OutP; rw [hVA]; omega) (by unfold OutP; rw [hVA]; omega)]
  have c0 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_CASH)) 208 (by decide) (by omega)
  have c1 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_CASH)) 256 (by decide) (by omega)
  have p0 := pre _ (by rw [c0]; omega) (by rw [c0]; omega) (by unfold SafeM; rw [c0]; omega)
    (by unfold OutP; rw [c0]; omega) (by unfold OutP; rw [c0]; omega)
  have p1 := pre _ (by rw [c1]; omega) (by rw [c1]; omega) (by unfold SafeM; rw [c1]; omega)
    (by unfold OutP; rw [c1]; omega) (by unfold OutP; rw [c1]; omega)
  have fs : ∀ b : UInt8, (b = 0 ∨ b = 1) → fld t market b R_CASH = fld s market b R_CASH := by
    intro b hb; rcases hb with rfl | rfl
    · unfold fld; rw [p0]
    · unfold fld; rw [p1]
  have hWF : ∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
      s.stackSp.toNat ≤ W.toNat →
      (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
      (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
      splBalance s' W = splBalance s W := by
    intro W hWL hWN hWs hW0 hW1 hW2 hW3 hW4
    rw [TW W hWL hWN hW0 hW1 hW2 hW3 hW4]
    have hWA := vault_addr W (by omega)
    unfold splBalance
    rw [pre _ (by rw [hWA]; omega) (by rw [hWA]; omega) (by unfold SafeM; rw [hWA]; omega)
      (by unfold OutP; rw [hWA]; omega) (by unfold OutP; rw [hWA]; omega)]
  refine ⟨by rw [TL.1, fs da hda], by rw [TL.2.1, pV], fun b hb hne => ?_, hWF, hPLen, hQLen, hUV⟩
  rw [← fs b hb]; unfold fld; rw [OC b hb hne]

theorem handleLiquidate_vault_entry {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      fld s' market da R_CASH = fld s market da R_CASH + repayReq.toNat ∧
      (splBalance s' dVault).toNat = (splBalance s dVault).toNat + repayReq.toNat ∧
      (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → fld s' market b R_CASH = fld s market b R_CASH) ∧
      (∀ W : AccountView, ACC_MEM_LO.toNat ≤ W.toNat → W.toNat + 500 < 2 ^ 64 →
        s.stackSp.toNat ≤ W.toNat →
        (W.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ W.toNat) →
        (W.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ W.toNat) → (W.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ W.toNat) →
        splBalance s' W = splBalance s W) ∧
      s.readU64 (pos + ABI.accDataLenOffset) = POS_SIZE ∧
      s.readU64 (liqPos + ABI.accDataLenOffset) = POS_SIZE ∧
      splMint s' liqDTok = splMint s' dVault) := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, -, H⟩ := handleLiquidate_vault_entry_pin h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, H⟩

/-! ## Run level: the vault ledger

For one market, `C b` is reserve b's tracked cash and `V b` is the SPL balance of the
market's vault for asset b (b = 0 SOL, b = 1 USDC). One instruction moves the ledger by one
VStep. The bridge theorems below show that every successful Deposit, Repay, Liquidate (inflow),
Borrow and Withdraw (outflow) is a VStep, from its entry state to its final state. -/

/-- The other asset's cash and vault balance are unchanged. -/
def Others (a : UInt8) (C V C' V' : UInt8 → Nat) : Prop :=
  ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → C' b = C b ∧ V' b = V b

/-- One instruction's effect on the vault ledger. -/
inductive VStep (C V C' V' : UInt8 → Nat) : Prop where
  | inflow (a : UInt8) (k : Nat) : (a = 0 ∨ a = 1) → C' a = C a + k → V' a = V a + k →
      Others a C V C' V' → VStep C V C' V'
  | outflow (a : UInt8) (k : Nat) : (a = 0 ∨ a = 1) → k ≤ C a → C' a = C a - k → V' a = V a - k →
      Others a C V C' V' → VStep C V C' V'
  | keep : (∀ b : UInt8, (b = 0 ∨ b = 1) → C' b = C b ∧ V' b = V b) → VStep C V C' V'

/-- An outside token transfer into a vault (anyone can send tokens to a token account): the
    vault balance grows, tracked cash does not. -/
def Donate (C V C' V' : UInt8 → Nat) : Prop :=
  ∃ (a : UInt8) (k : Nat), (a = 0 ∨ a = 1) ∧ C' a = C a ∧ V' a = V a + k ∧ Others a C V C' V'

/-- RV1. A VStep keeps vault = cash + d for any fixed surplus d. -/
theorem vstep_surplus {C V C' V' : UInt8 → Nat} (hs : VStep C V C' V') (b : UInt8) (hb : b = 0 ∨ b = 1)
    (d : Nat) (h : V b = C b + d) : V' b = C' b + d := by
  cases hs with
  | inflow a k ha hC hV ho =>
    by_cases hab : b = a
    · subst hab; rw [hC, hV, h]; omega
    · obtain ⟨e1, e2⟩ := ho b hb hab; rw [e1, e2, h]
  | outflow a k ha hk hC hV ho =>
    by_cases hab : b = a
    · subst hab; rw [hC, hV, h]; omega
    · obtain ⟨e1, e2⟩ := ho b hb hab; rw [e1, e2, h]
  | keep hk => obtain ⟨e1, e2⟩ := hk b hb; rw [e1, e2, h]

/-- RV2. A VStep or an outside transfer in keeps cash <= vault. -/
theorem vstepD_le {C V C' V' : UInt8 → Nat} (hs : VStep C V C' V' ∨ Donate C V C' V') (b : UInt8)
    (hb : b = 0 ∨ b = 1) (h : C b ≤ V b) : C' b ≤ V' b := by
  rcases hs with hs | ⟨a, k, ha, hC, hV, ho⟩
  · have := vstep_surplus hs b hb (V b - C b) (by omega)
    omega
  · by_cases hab : b = a
    · subst hab; rw [hC, hV]; omega
    · obtain ⟨e1, e2⟩ := ho b hb hab; rw [e1, e2]; exact h

/-- RV3 (run level, exact). If every instruction in a run is a VStep (no outside transfers
    into or out of the vaults), the surplus vault - cash never changes. -/
theorem run_vault_surplus (C V : Nat → UInt8 → Nat) (b : UInt8) (hb : b = 0 ∨ b = 1) (d : Nat) :
    ∀ n : Nat, (∀ i < n, VStep (C i) (V i) (C (i + 1)) (V (i + 1))) →
      V 0 b = C 0 b + d → V n b = C n b + d := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro hs h0
    exact vstep_surplus (hs k (Nat.lt_succ_self k)) b hb d (ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)) h0)

/-- RV4 (run level from InitMarket). Starting from the state InitMarket leaves (both cash
    fields 0) with empty vaults, a run of VSteps has vault balance = tracked cash for both
    assets at every point. -/
theorem run_vault_eq_cash (C V : Nat → UInt8 → Nat)
    (h0 : ∀ b : UInt8, (b = 0 ∨ b = 1) → C 0 b = 0 ∧ V 0 b = 0) (n : Nat)
    (hs : ∀ i < n, VStep (C i) (V i) (C (i + 1)) (V (i + 1))) :
    ∀ b : UInt8, (b = 0 ∨ b = 1) → V n b = C n b := by
  intro b hb
  have := run_vault_surplus C V b hb 0 n hs (by rw [(h0 b hb).1, (h0 b hb).2])
  simpa using this

/-- RV5 (run level, outside transfers in allowed). If every instruction is a VStep or an
    outside transfer into a vault, cash <= vault balance at every point (from InitMarket:
    cash 0). Outside transfers OUT of a vault are not allowed by this statement. -/
theorem run_cash_le_vault (C V : Nat → UInt8 → Nat) (b : UInt8) (hb : b = 0 ∨ b = 1) :
    ∀ n : Nat, (∀ i < n, VStep (C i) (V i) (C (i + 1)) (V (i + 1)) ∨ Donate (C i) (V i) (C (i + 1)) (V (i + 1))) →
      C 0 b ≤ V 0 b → C n b ≤ V n b := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro hs h0
    exact vstepD_le (hs k (Nat.lt_succ_self k)) b hb (ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)) h0)

set_option maxHeartbeats 4000000 in
/-- Bridge: every successful Deposit is one VStep (inflow) of the vault ledger
    when C and V are read off its entry and final states (C from the market's two cash fields,
    V a from the vault account it was given) and the other asset's vault balance is unchanged
    (assumption: that vault is not one of the instruction's token accounts). Hypotheses as handleDeposit_vault_entry. -/
theorem handleDeposit_vstep {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hK, H⟩ := handleDeposit_vault_entry h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' hVo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨E1, E2, E3, -⟩ := E
    exact VStep.inflow a amount.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- Bridge: every successful Repay is one VStep (inflow) of the vault ledger
    when C and V are read off its entry and final states (C from the market's two cash fields,
    V a from the vault account it was given) and the other asset's vault balance is unchanged
    (assumption: that vault is not one of the instruction's token accounts). Hypotheses as handleRepay_vault_entry. -/
theorem handleRepay_vstep {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hK, H⟩ := handleRepay_vault_entry h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' hVo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨E1, E2, E3, -⟩ := E
    exact VStep.inflow a pay.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- Bridge: every successful Liquidate is one VStep (inflow) of the vault ledger
    when C and V are read off its entry and final states (C from the market's two cash fields,
    V da from the vault account it was given) and the other asset's vault balance is unchanged
    (assumption: that vault is not one of the instruction's token accounts). Hypotheses as handleLiquidate_vault_entry. -/
theorem handleLiquidate_vstep {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V da = (splBalance s dVault).toNat → V' da = (splBalance s' dVault).toNat →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → V' b = V b) →
        VStep C V C' V') := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hK, H⟩ := handleLiquidate_vault_entry h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 => by
    intro C V C' V' hC hV hV' hVo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
    obtain ⟨E1, E2, E3, -⟩ := E
    exact VStep.inflow da repayReq.toNat x1 (by rw [(hC da x1).1, (hC da x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- Bridge: every successful Borrow is one VStep (outflow) of the vault ledger
    when C and V are read off its entry and final states (C from the market's two cash fields,
    V a from the vault account it was given) and the other asset's vault balance is unchanged
    (assumption: that vault is not one of the instruction's token accounts). Hypotheses as handleBorrow_vault_entry. -/
theorem handleBorrow_vstep {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hK, H⟩ := handleBorrow_vault_entry h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 => by
    intro C V C' V' hC hV hV' hVo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    obtain ⟨E0, E1, -, E2, E3, -⟩ := E
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- Bridge: every successful Withdraw is one VStep (outflow) of the vault ledger
    when C and V are read off its entry and final states (C from the market's two cash fields,
    V a from the vault account it was given) and the other asset's vault balance is unchanged
    (assumption: that vault is not one of the instruction's token accounts). Hypotheses as handleWithdraw_vault_entry. -/
theorem handleWithdraw_vstep {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hK, H⟩ := handleWithdraw_vault_entry h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 => by
    intro C V C' V' hC hV hV' hVo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    obtain ⟨E0, E1, -, E2, E3, -⟩ := E
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩


/-! ## Bridges with the other vault framed

The same bridges, with the assumption "the other asset's vault balance is unchanged" replaced
by a proved frame: if the other asset's vault is an account Wo that sits apart (500 bytes) from
every account the instruction touches and above the stack pointer, its balance is unchanged. -/

set_option maxHeartbeats 4000000 in
/-- handleDeposit bridge with the other vault framed (see the section note). -/
theorem handleDeposit_vstep_framed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleDeposit a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg userTok mint vault user : AccountView) (a : UInt8) (amount : UInt64) (s0 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      TransferInPre s0 tokenProg userTok mint vault user →
      200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ Wo : AccountView, ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ Wo.toNat) →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hK, H⟩ := handleDeposit_vault_entry h
  exact ⟨market, pos, tokenProg, userTok, mint, vault, user, a, amount, s0, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' Wo hWL hWN hWs w0 w1 w2 w3 hWo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨E1, E2, E3, EW, -⟩ := E
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.inflow a amount.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- handleRepay bridge with the other vault framed (see the section note). -/
theorem handleRepay_vstep_framed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleRepay a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg payerTok mint vault payer : AccountView) (a : UInt8) (pay : UInt64) (u4 : SvmState),
      VaultKeyOK s market vault payerTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (payerTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ payerTok.toNat) →
      TransferInPre u4 tokenProg payerTok mint vault payer →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ Wo : AccountView, ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ payerTok.toNat ∨ payerTok.toNat + 500 ≤ Wo.toNat) →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hK, H⟩ := handleRepay_vault_entry h
  exact ⟨market, pos, tokenProg, payerTok, mint, vault, payer, a, pay, u4, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => by
    intro C V C' V' hC hV hV' Wo hWL hWN hWs w0 w1 w2 w3 hWo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    obtain ⟨E1, E2, E3, EW, -⟩ := E
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.inflow a pay.toNat x1 (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- handleBorrow bridge with the other vault framed (see the section note). -/
theorem handleBorrow_vstep_framed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleBorrow a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s1 s2 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s2 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ Wo : AccountView, ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ Wo.toNat) →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hK, H⟩ := handleBorrow_vault_entry h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s1, s2, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 => by
    intro C V C' V' hC hV hV' Wo hWL hWN hWs w0 w1 w2 w3 hWo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    obtain ⟨E0, E1, -, E2, E3, EW, -⟩ := E
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- handleWithdraw bridge with the other vault framed (see the section note). -/
theorem handleWithdraw_vstep_framed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleWithdraw a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos tokenProg vault mint userTok auth : AccountView) (a : UInt8) (amount : UInt64)
      (s2 s3 : SvmState),
      VaultKeyOK s market vault userTok a ∧ (
      (a = 0 ∨ a = 1) → market.toNat + 500 < 2 ^ 64 → pos.toNat + 500 < 2 ^ 64 →
      (pos.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ pos.toNat) →
      ACC_MEM_LO.toNat ≤ market.toNat → ACC_MEM_LO.toNat ≤ pos.toNat →
      (vault.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ userTok.toNat) →
      (vault.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ vault.toNat) →
      (userTok.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ userTok.toNat) →
      544 ≤ s2.stackSp.toNat → s2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      TransferOutPre s3 tokenProg vault mint userTok auth (AccountView.keyPtr market) →
      128 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ market.toNat → s.stackSp.toNat ≤ pos.toNat →
      s.stackSp.toNat ≤ vault.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V a = (splBalance s vault).toNat → V' a = (splBalance s' vault).toNat →
        ∀ Wo : AccountView, ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ vault.toNat ∨ vault.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ userTok.toNat ∨ userTok.toNat + 500 ≤ Wo.toNat) →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hK, H⟩ := handleWithdraw_vault_entry h
  exact ⟨market, pos, tokenProg, vault, mint, userTok, auth, a, amount, s2, s3, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 => by
    intro C V C' V' hC hV hV' Wo hWL hWN hWs w0 w1 w2 w3 hWo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    obtain ⟨E0, E1, -, E2, E3, EW, -⟩ := E
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ a → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3]
    exact VStep.outflow a amount.toNat x1 (by rw [(hC a x1).1]; exact E0)
      (by rw [(hC a x1).1, (hC a x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

set_option maxHeartbeats 4000000 in
/-- handleLiquidate bridge with the other vault framed (see the section note). -/
theorem handleLiquidate_vstep_framed {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleLiquidate a0 progId ix ixLen s = .ok () s') :
    ∃ (market pos liqPos tokenProg liqDTok dMint dVault liq : AccountView) (da ca : UInt8)
      (repayReq : UInt64) (s2 : SvmState),
      VaultKeyOK s market dVault liqDTok da ∧ (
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
      s.stackSp.toNat ≤ liqPos.toNat → s.stackSp.toNat ≤ dVault.toNat →
      ∀ (C V C' V' : UInt8 → Nat),
        (∀ b : UInt8, (b = 0 ∨ b = 1) → C b = fld s market b R_CASH ∧ C' b = fld s' market b R_CASH) →
        V da = (splBalance s dVault).toNat → V' da = (splBalance s' dVault).toNat →
        ∀ Wo : AccountView, ACC_MEM_LO.toNat ≤ Wo.toNat → Wo.toNat + 500 < 2 ^ 64 →
          s.stackSp.toNat ≤ Wo.toNat →
          (Wo.toNat + 500 ≤ market.toNat ∨ market.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ pos.toNat ∨ pos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ liqPos.toNat ∨ liqPos.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ liqDTok.toNat ∨ liqDTok.toNat + 500 ≤ Wo.toNat) →
          (Wo.toNat + 500 ≤ dVault.toNat ∨ dVault.toNat + 500 ≤ Wo.toNat) →
          (∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da →
            V b = (splBalance s Wo).toNat ∧ V' b = (splBalance s' Wo).toNat) →
        VStep C V C' V') := by
  obtain ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hK, H⟩ := handleLiquidate_vault_entry h
  exact ⟨market, pos, liqPos, tokenProg, liqDTok, dMint, dVault, liq, da, ca, repayReq, s2, hK, fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 => by
    intro C V C' V' hC hV hV' Wo hWL hWN hWs w0 w1 w2 w3 w4 hWo
    have E := H x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
    obtain ⟨E1, E2, E3, EW, -⟩ := E
    have hVo : ∀ b : UInt8, (b = 0 ∨ b = 1) → b ≠ da → V' b = V b := fun b hb hne => by
      rw [(hWo b hb hne).1, (hWo b hb hne).2, EW Wo hWL hWN hWs w0 w1 w2 w3 w4]
    exact VStep.inflow da repayReq.toNat x1 (by rw [(hC da x1).1, (hC da x1).2]; exact E1)
      (by rw [hV, hV']; exact E2)
      (fun b hb hne => ⟨by rw [(hC b hb).1, (hC b hb).2]; exact E3 b hb hne, hVo b hb hne⟩)⟩

end Loanr.Proofs.VaultRun
