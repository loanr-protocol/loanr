/-
  loanr proofs, part 15: frame facts for the PDA-signed SPL token transfer, from
  lean-svm's compiled-CPI spec (tokenTransferCheckedSigned_general_frame). That spec
  assumes the CPI handler behaves like the real SPL Token program (CpiPolicyAgave).
-/
import LoanrProofs.GateFrame

namespace Loanr.Proofs.CpiFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI

/-- An 8-byte read away from both token accounts (and in account memory) is unchanged by a
    successful PDA-signed transferChecked, under lean-svm's SPL Token CPI policy. -/
theorem signed_transfer_read {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s')
    (p : UInt64) (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hp8 : p.toNat + 8 ≤ 2 ^ 64)
    (hs : p.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ p.toNat)
    (hd : p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ p.toNat) :
    s'.readU64 p = s.readU64 p := by
  obtain ⟨-, -, -, -, -, -, hSL, hDL, hFr⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_frame hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId
      hSrcOk hDstOk hOk
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hS := hSrcOk.2; rw [hSL, h165] at hS
  have hD := hDstOk.2; rw [hDL, h165] at hD
  have hSD : (AccountView.dataPtr src).toNat = src.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hDD : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hSD, h64]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDD, h64]
  have hSL' : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDL' : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have e65 : (65 : UInt64).toNat = 65 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_eq_of_mem_agree hp8 (fun x hx => hFr x ?_ ?_ ?_ ?_ ?_)
  all_goals unfold inSpanNat at hx
  all_goals (try unfold inSpan)
  · omega
  · rw [hS64, e65]; omega
  · rw [hD64, e8]; omega
  · rw [hSL', e8]; omega
  · rw [hDL', e8]; omega

/-- The user-signed transferChecked: an 8-byte account-memory read away from both token
    accounts is unchanged, under lean-svm's SPL Token CPI policy and the preconditions of
    its compiled spec (tokenTransferChecked_general_ok). -/
theorem unsigned_transfer_read {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat)
    (hSrcNW : source.toNat + 88 + (s0.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat)
    (hDstNW : dest.toNat + 88 + (s0.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s0 source ≠ accKey s0 dest) (hSlotsDisj : spansDisjoint source 253 dest 253)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost)
    (p : UInt64) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hp8 : p.toNat + 8 ≤ 2 ^ 64)
    (hs : p.toNat + 8 ≤ source.toNat ∨ source.toNat + 253 ≤ p.toNat)
    (hd : p.toNat + 8 ≤ dest.toNat ∨ dest.toNat + 253 ≤ p.toNat) :
    sPost.readU64 p = s0.readU64 p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -⟩ :=
    SplTokenSpecs.tokenTransferChecked_general_ok hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW
      hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hOk
  have hSD : (AccountView.dataPtr source).toNat = source.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hDD : (AccountView.dataPtr dest).toNat = dest.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hS64 : (AccountView.dataPtr source + 64).toNat = source.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hSD, h64]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDD, h64]
  have hSL' : (source + ABI.accLamportsOffset).toNat = source.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDL' : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have e65 : (65 : UInt64).toNat = 65 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_eq_of_mem_agree hp8 (fun x hx => hFr x ?_ ?_)
  all_goals unfold inSpanNat at hx
  · omega
  · unfold SplTokenSpecs.SplTransferFootprintGen inSpan
    rw [hS64, hD64, hSL', hDL', e65, e8]
    omega

end Loanr.Proofs.CpiFrame

#print axioms Loanr.Proofs.CpiFrame.signed_transfer_read
#print axioms Loanr.Proofs.CpiFrame.unsigned_transfer_read
