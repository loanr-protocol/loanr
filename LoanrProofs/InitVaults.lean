/-
  loanr proofs, part 43 (solvency gap 1): InitMarket leaves both vaults empty.
  checkVault requires the vault's SPL amount to be 0; the two PDA-signed self-transfers of 0
  leave all account memory unchanged (lean-svm SPL policy, tokenTransferCheckedSigned_self_ok);
  the market writes after that never touch the vaults. So on the final state of a successful
  InitMarket both vault balances are 0, and the market's stored vault keys are those two vaults.
  Together with handleInit_zero this is the start state of the run-level ledger.
-/
import LoanrProofs.InitCash
import LoanrProofs.VaultKey
import LeanSVM.Verify.SplTransferAuto
import LoanrProofs.Pin
namespace Loanr.Proofs.InitVaults
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame Loanr.Proofs.PreFrames
open Loanr.Proofs.InitCash Loanr.Proofs.Accrue Loanr.Proofs.Pin

set_option maxHeartbeats 4000000 in
/-- IV1. A successful checkVault changes nothing and proves the vault's SPL amount is 0. -/
theorem checkVault_amount {v m a : AccountView} {u : Unit} {s s' : SvmState}
    (h : checkVault v m a s = .ok u s') : s' = s ∧ splBalance s v = 0 := by
  unfold checkVault at h
  svm_peel_all h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp h
  refine ⟨hs, ?_⟩
  unfold splBalance
  have e : SPL_TOKEN_AMOUNT_OFF = TA_AMOUNT := rfl
  rw [e]; assumption

set_option maxHeartbeats 4000000 in
/-- IV1b. A successful checkVault also proves the vault is a non-duplicate slot and holds
    the given mint. -/
theorem checkVault_mint {v m a : AccountView} {u : Unit} {s s' : SvmState}
    (h : checkVault v m a s = .ok u s') :
    s.readU8 v = ABI.nonDupMarker ∧
    readPubkey s (AccountView.dataPtr v + TA_MINT) = readPubkey s (AccountView.keyPtr m) := by
  unfold checkVault at h
  svm_peel_all h
  exact ⟨by assumption, by assumption⟩

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- IV2 (gap 1). Every successful InitMarket leaves both vaults (the SOL and USDC token
    accounts it was given) with SPL balance 0 on its final state, and the market's stored
    vault keys are exactly those two accounts' keys. Hypotheses: the CPI handler acts like
    the real SPL Token program (lean-svm CpiPolicyAgave, as in every other CPI theorem here),
    1000+ bytes of stack, the seven accounts in account memory, each vault 500+ bytes from
    the market account, and the token program account is SPL Token. -/
theorem handleInit_vaults_empty {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    ∃ (auth solVault usdcVault solMint usdcMint tokenProg : AccountView),
      Chain6 s a0 auth solVault usdcVault solMint usdcMint tokenProg ∧
      ∀ (pid : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave pid hCpi → s.cpiHandler = hCpi →
      1000 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x ∈ [a0, auth, solVault, usdcVault, solMint, usdcMint, tokenProg],
        ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat + 500 < 2 ^ 64) →
      (solVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ solVault.toNat) →
      (usdcVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ usdcVault.toNat) →
      accKey s tokenProg = splTokenProgId →
      splBalance s' solVault = 0 ∧ splBalance s' usdcVault = 0 ∧
      readPubkey s' (AccountView.dataPtr a0 + vaultOff 0) = readPubkey s' (AccountView.keyPtr solVault) ∧
      readPubkey s' (AccountView.dataPtr a0 + vaultOff 1) = readPubkey s' (AccountView.keyPtr usdcVault) ∧
      ((s.readU8 solVault = ABI.nonDupMarker → s.readU8 usdcVault = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr solVault) = readPubkey s (AccountView.keyPtr usdcVault) →
        solVault = usdcVault) →
       readPubkey s' (AccountView.dataPtr a0 + vaultOff 0) ≠ readPubkey s' (AccountView.dataPtr a0 + vaultOff 1)) := by
  unfold handleInit at h
  svm_peel_all h
  rename_i _ auth _ solVault _ usdcVault _ solMint _ usdcMint _ tokenProg _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, ?_⟩
  intro pid hCpi hPol hHand hSp1 hSp2 hAcc hDS hDU hTok
  have A := fun x hx => hAcc x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAcc
  obtain ⟨⟨hM1, hM2⟩, ⟨hA1, hA2⟩, ⟨hS1, hS2⟩, ⟨hU1, hU2⟩, ⟨hm1, hm2⟩, ⟨hn1, hn2⟩, ⟨hT1, hT2⟩⟩ := hAcc
  obtain ⟨u1, s1, hc1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨e1, b1⟩ := checkVault_amount hc1
  obtain ⟨nd1, mi1⟩ := checkVault_mint hc1
  subst s1
  try dsimp only at h
  obtain ⟨u2, s2, hc2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨e2, b2⟩ := checkVault_amount hc2
  obtain ⟨nd2, mi2⟩ := checkVault_mint hc2
  subst s2
  try dsimp only at h
  obtain ⟨bump, s3, hl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e3 : s3 = s := pure_state hl
  subst s3
  try dsimp only at h
  obtain ⟨u4, s4, ht1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨u5, s5, ht2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨now, s6, hN, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  have hKa : (AccountView.keyPtr a0).toNat = a0.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have hKt : (AccountView.keyPtr tokenProg).toNat = tokenProg.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have hStk : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨sp4, hh4, -, -, mem4, -⟩ := LeanSVM.Verify.SplTransferAuto.tokenTransferCheckedSigned_self_ok hPol hHand (by omega) hSp2 hT1 (by omega) hTok
    hS1 (by omega) hS1 (by omega) hm1 (by omega) hA1 (by omega) (by rw [hKa]; omega) (by rw [hKa]; omega) rfl ht1
  have e448 : (448 : UInt64).toNat = 448 := rfl
  have sp4' : s4.stackSp.toNat = s.stackSp.toNat - 448 := by rw [sp4, u64_sub_toNat_noWrap (by omega), e448]
  have hTok4 : accKey s4 tokenProg = splTokenProgId := by
    rw [← hTok]; unfold accKey
    exact readPubkey_eq_of_mem_agree (by rw [hKt]; omega) (fun x hx => mem4 x (by unfold inSpanNat at hx; omega))
  obtain ⟨sp5, hh5, -, -, mem5, -⟩ := LeanSVM.Verify.SplTransferAuto.tokenTransferCheckedSigned_self_ok hPol (by rw [hh4, hHand]) (by omega) (by omega) hT1 (by omega) hTok4
    hU1 (by omega) hU1 (by omega) hn1 (by omega) hA1 (by omega) (by rw [hKa]; omega) (by rw [hKa]; omega) rfl ht2
  have sp5' : s5.stackSp.toNat = s4.stackSp.toNat - 448 := by rw [sp5, u64_sub_toNat_noWrap (by omega), e448]
  have FN := unixNow_fr (by omega) hN
  obtain ⟨⟨⟩, z, hZ, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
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
  have hD : (AccountView.dataPtr a0).toNat = a0.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hn : (MARKET_SIZE >>> 3).toNat = 27 := by decide
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have ZW := zeroWords_exact _ _ _ _ _ (by rw [hD, hn, hZ0]; omega) hZ
  rw [hD, hn, hZ0] at ZW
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
  have back : ∀ q : UInt64, q.toNat + 16 ≤ 2 ^ 64 → ACC_MEM_LO.toNat ≤ q.toNat →
      (q.toNat + 8 ≤ a0.toNat + 88 ∨ a0.toNat + 304 ≤ q.toNat) → s'.readU64 q = s.readU64 q := by
    intro q hq16 hqlo hqd
    have hq : q.toNat + 8 ≤ 2 ^ 64 := by omega
    rw [hs, rd_wr_ne _ _ _ _ (by omega) hq (by rw [aI1]; omega),
      rd_wr_ne _ _ _ _ (by omega) hq (by rw [aI0]; omega),
      pubkeyCopy_read hp3 (by rw [dU]; omega) q hq (by rw [dU]; omega),
      pubkeyCopy_read hp2 (by rw [dS]; omega) q hq (by rw [dS]; omega),
      pubkeyCopy_read hp1 (by rw [dA]; omega) q hq (by rw [dA]; omega),
      rd_wr_ne _ _ _ _ (by omega) hq (by rw [aTs]; omega),
      rd_wr8_ne _ _ _ _ hq (by rw [aBp]; omega),
      rd_wr_ne _ _ _ _ (by omega) hq (by rw [aMg]; omega)]
    rw [readU64_eq_of_mem_agree hq (fun x hx => ZW.2.2 x (by unfold inSpanNat at hx; omega))]
    rw [FN.2.2 q (by omega) hq16]
    rw [readU64_eq_of_mem_agree hq (fun x hx => mem5 x (by unfold inSpanNat at hx; omega))]
    exact readU64_eq_of_mem_agree hq (fun x hx => mem4 x (by unfold inSpanNat at hx; omega))
  have hSD : (AccountView.dataPtr solVault).toNat = solVault.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hUD : (AccountView.dataPtr usdcVault).toNat = usdcVault.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have e64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have qS : (AccountView.dataPtr solVault + SPL_TOKEN_AMOUNT_OFF).toNat = solVault.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hSD, e64]; omega), hSD, e64]
  have qU : (AccountView.dataPtr usdcVault + SPL_TOKEN_AMOUNT_OFF).toNat = usdcVault.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hUD, e64]; omega), hUD, e64]
  have hKs : (AccountView.keyPtr solVault).toNat = solVault.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have hKu : (AccountView.keyPtr usdcVault).toNat = usdcVault.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have K3 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [dU]; omega) hp3
  have K2 := LeanSVM.CPI.pubkeyCopy_preserves_outside _ _ _ _ (by rw [dS]; omega) hp2
  have P2 := (pubkeyCopy_ok_iff _ _ _ _ (by unfold spansDisjoint; rw [dS, hKs, e32]; omega)
    (by rw [dS]; omega) (by rw [hKs]; omega)).mp hp2
  have P3 := (pubkeyCopy_ok_iff _ _ _ _ (by unfold spansDisjoint; rw [dU, hKu, e32]; omega)
    (by rw [dU]; omega) (by rw [hKu]; omega)).mp hp3
  have m3 : ∀ x : UInt64, (x.toNat < a0.toNat + 240 ∨ a0.toNat + 248 ≤ x.toNat) →
      (x.toNat < a0.toNat + 288 ∨ a0.toNat + 296 ≤ x.toNat) → s'.mem x = p3.mem x := by
    intro x h1 h2
    rw [hs, mem_writeU64_outside_nat _ _ _ _ (by rw [aI1]; omega) (by rw [aI1]; omega),
      mem_writeU64_outside_nat _ _ _ _ (by rw [aI0]; omega) (by rw [aI0]; omega)]
  have v0 : vaultOff 0 = M_SOL_VAULT := rfl
  have v1 : vaultOff 1 = M_USDC_VAULT := rfl
  have bP : ∀ k : UInt64, ACC_MEM_LO.toNat ≤ k.toNat → k.toNat + 48 ≤ 2 ^ 64 →
      (k.toNat + 32 ≤ a0.toNat + 88 ∨ a0.toNat + 304 ≤ k.toNat) → readPubkey s' k = readPubkey s k := by
    intro k h1 h2 h3
    have e8 : (k + 8).toNat = k.toNat + 8 := u64_add_toNat_noWrap (by have : (8:UInt64).toNat = 8 := rfl; omega)
    have e16 : (k + 16).toNat = k.toNat + 16 := u64_add_toNat_noWrap (by have : (16:UInt64).toNat = 16 := rfl; omega)
    have e24 : (k + 24).toNat = k.toNat + 24 := u64_add_toNat_noWrap (by have : (24:UInt64).toNat = 24 := rfl; omega)
    unfold readPubkey
    rw [back k (by omega) h1 (by omega), back (k + 8) (by rw [e8]; omega) (by rw [e8]; omega) (by rw [e8]; omega),
      back (k + 16) (by rw [e16]; omega) (by rw [e16]; omega) (by rw [e16]; omega),
      back (k + 24) (by rw [e24]; omega) (by rw [e24]; omega) (by rw [e24]; omega)]
  have keysDiffer : (s.readU8 solVault = ABI.nonDupMarker → s.readU8 usdcVault = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr solVault) = readPubkey s (AccountView.keyPtr usdcVault) →
        solVault = usdcVault) →
      readPubkey s' (AccountView.keyPtr solVault) ≠ readPubkey s' (AccountView.keyPtr usdcVault) := by
    intro hRT heq
    rw [bP _ (by rw [hKs]; omega) (by rw [hKs]; omega) (by rw [hKs]; omega),
      bP _ (by rw [hKu]; omega) (by rw [hKu]; omega) (by rw [hKu]; omega)] at heq
    have e := hRT nd1 nd2 heq
    subst e
    have mm : readPubkey s (AccountView.keyPtr solMint) = readPubkey s (AccountView.keyPtr usdcMint) := by
      rw [← mi1, ← mi2]
    have w := congrArg Pubkey.w0 mm
    simp only [readPubkey] at w
    obtain ⟨⟨⟨hW, -⟩, -⟩, -⟩ := (‹_› : ((s.readU64 (AccountView.keyPtr solMint + 0) = WSOL_W0 ∧ _) ∧ _) ∧ _)
    obtain ⟨⟨⟨hU, -⟩, -⟩, -⟩ := (‹_› : ((s.readU64 (AccountView.keyPtr usdcMint + 0) = USDC_W0 ∧ _) ∧ _) ∧ _)
    simp only [UInt64.add_zero] at hW hU
    rw [hW, hU] at w
    exact absurd w (by decide)
  have S0 : readPubkey s' (AccountView.dataPtr a0 + vaultOff 0) = readPubkey s' (AccountView.keyPtr solVault) := by
    rw [v0]
    calc readPubkey s' (AccountView.dataPtr a0 + M_SOL_VAULT)
        = readPubkey p2 (AccountView.dataPtr a0 + M_SOL_VAULT) :=
          readPubkey_eq_of_mem_agree (by rw [dS]; omega) (fun x hx => by
            unfold inSpanNat at hx; rw [dS] at hx
            rw [m3 x (by omega) (by omega), K3.2 x (by rw [dU]; omega)])
      _ = readPubkey p1 (AccountView.keyPtr solVault) := by
          rw [P2, readPubkey_writePubkey_same _ _ _ (by rw [dS]; omega)]
      _ = readPubkey s' (AccountView.keyPtr solVault) :=
          (readPubkey_eq_of_mem_agree (by rw [hKs]; omega) (fun x hx => by
            unfold inSpanNat at hx; rw [hKs] at hx
            rw [m3 x (by omega) (by omega), K3.2 x (by rw [dU]; omega), K2.2 x (by rw [dS]; omega)])).symm
  have S1 : readPubkey s' (AccountView.dataPtr a0 + vaultOff 1) = readPubkey s' (AccountView.keyPtr usdcVault) := by
    rw [v1]
    calc readPubkey s' (AccountView.dataPtr a0 + M_USDC_VAULT)
        = readPubkey p3 (AccountView.dataPtr a0 + M_USDC_VAULT) :=
          readPubkey_eq_of_mem_agree (by rw [dU]; omega) (fun x hx => by
            unfold inSpanNat at hx; rw [dU] at hx
            rw [m3 x (by omega) (by omega)])
      _ = readPubkey p2 (AccountView.keyPtr usdcVault) := by
          rw [P3, readPubkey_writePubkey_same _ _ _ (by rw [dU]; omega)]
      _ = readPubkey s' (AccountView.keyPtr usdcVault) :=
          (readPubkey_eq_of_mem_agree (by rw [hKu]; omega) (fun x hx => by
            unfold inSpanNat at hx; rw [hKu] at hx
            rw [m3 x (by omega) (by omega), K3.2 x (by rw [dU]; omega)])).symm
  refine ⟨?_, ?_, S0, S1, fun hRT => by rw [S0, S1]; exact keysDiffer hRT⟩
  · rw [← b1]; unfold splBalance; exact back _ (by rw [qS]; omega) (by rw [qS]; omega) (by rw [qS]; omega)
  · rw [← b2]; unfold splBalance; exact back _ (by rw [qU]; omega) (by rw [qU]; omega) (by rw [qU]; omega)
/-- IV3. The ledger start state after InitMarket, both assets: tracked cash 0, total shares 0,
    vault balance 0, and the market's stored vault key is the key of that (empty) vault.
    Also: the two stored vault keys differ, given the runtime fact that two non-duplicate
    account slots of one instruction never carry the same key (the two vaults hold
    different mints, WSOL and USDC, so they cannot be the same account).
    Hypotheses: as IV2 (CPI handler acts like SPL Token, stack room, accounts in account
    memory, the two vaults 500+ bytes from the market, token program key). -/
theorem handleInit_ledger_zero {a0 : AccountView} {progId ix ixLen : UInt64} {s s' : SvmState}
    (h : handleInit a0 progId ix ixLen s = .ok () s') :
    ∃ (auth solVault usdcVault solMint usdcMint tokenProg : AccountView),
      Chain6 s a0 auth solVault usdcVault solMint usdcMint tokenProg ∧
      ∀ (pid : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave pid hCpi → s.cpiHandler = hCpi →
      1000 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x ∈ [a0, auth, solVault, usdcVault, solMint, usdcMint, tokenProg],
        ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat + 500 < 2 ^ 64) →
      (solVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ solVault.toNat) →
      (usdcVault.toNat + 500 ≤ a0.toNat ∨ a0.toNat + 500 ≤ usdcVault.toNat) →
      accKey s tokenProg = splTokenProgId →
      (∀ b : UInt8, (b = 0 ∨ b = 1) →
        fld s' a0 b R_CASH = 0 ∧ fld s' a0 b R_SHARES = 0 ∧
        (splBalance s' (if b = 0 then solVault else usdcVault)).toNat = 0 ∧
        readPubkey s' (AccountView.dataPtr a0 + vaultOff b) =
          readPubkey s' (AccountView.keyPtr (if b = 0 then solVault else usdcVault))) ∧
      ((s.readU8 solVault = ABI.nonDupMarker → s.readU8 usdcVault = ABI.nonDupMarker →
        readPubkey s (AccountView.keyPtr solVault) = readPubkey s (AccountView.keyPtr usdcVault) →
        solVault = usdcVault) →
       readPubkey s' (AccountView.dataPtr a0 + vaultOff 0) ≠ readPubkey s' (AccountView.dataPtr a0 + vaultOff 1)) := by
  obtain ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, hPin, H⟩ := handleInit_vaults_empty h
  refine ⟨auth, solVault, usdcVault, solMint, usdcMint, tokenProg, hPin, ?_⟩
  intro pid hCpi hPol hHand hSp1 hSp2 hAcc hDS hDU hTok
  obtain ⟨E1, E2, E3, E4, E5⟩ := H pid hCpi hPol hHand hSp1 hSp2 hAcc hDS hDU hTok
  refine ⟨fun b hb => ?_, E5⟩
  have hM : a0.toNat + 500 < 2 ^ 64 := (hAcc a0 (by simp)).2
  obtain ⟨Z1, Z2⟩ := handleInit_zero h hM b hb
  rcases hb with rfl | rfl
  · exact ⟨Z1, Z2, by simp [E1], by simpa using E3⟩
  · exact ⟨Z1, Z2, by simp [E2], by simpa using E4⟩

end Loanr.Proofs.InitVaults
