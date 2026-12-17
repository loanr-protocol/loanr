/-
  loanr proofs, part 16: the payout tail of Borrow and Withdraw (borrow-limit check, then
  the PDA-signed transfer out of the vault) leaves the market and position fields alone.
-/
import LoanrProofs.CpiFrame

namespace Loanr.Proofs.PayoutFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Program Loanr.Proofs.Accrue Loanr.Proofs.GateFrame Loanr.Proofs.CpiFrame

/-- The preconditions lean-svm's compiled SPL transfer spec needs at the CPI state s:
    the CPI handler acts like the real SPL Token program (CpiPolicyAgave), the token
    program account is the SPL Token program, and both token accounts are in account
    memory without address overflow. -/
def TransferPre (s : SvmState) (tokProg src dst : AccountView) : Prop :=
  ∃ (progId : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave progId hCpi ∧ s.cpiHandler = hCpi ∧
    ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64 ∧ accKey s tokProg = splTokenProgId ∧
    (ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64) ∧
    (ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)

/-- PF1. After the bookkeeping state s1: if the borrow-limit check passes (s1 to s2) and
    the signed transfer succeeds (s2 to s'), any 8-byte account-memory read away from the
    two token accounts is the same in s' as in s1. Needs 544 bytes of stack room at s1
    and the stack below account memory. -/
theorem payout_read {market pos pS pU : AccountView} {now : UInt64}
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s1 s2 s' : SvmState}
    (hRW : requireWithinBorrowLimit market pos pS pU now s1 = .ok () s2)
    (hT : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s2 = .ok () s')
    (hPre : TransferPre s2 tokProg src dst)
    (hSp : 544 ≤ s1.stackSp.toNat) (hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (p : UInt64) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hp16 : p.toNat + 16 ≤ 2 ^ 64)
    (hs : p.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ p.toNat)
    (hd : p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ p.toNat) :
    s'.readU64 p = s1.readU64 p := by
  obtain ⟨progId, hCpi, hPol, hHand, hTokLo, hTokNW, hTokId, hSrcOk, hDstOk⟩ := hPre
  have F := requireWithinBorrowLimit_fr (by omega) hRW
  have hAS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rw [signed_transfer_read hPol hHand (by have := F.1; omega) (by have := F.2.1; omega) hTokLo hTokNW hTokId
      hSrcOk hDstOk hT p (by omega) (by omega) hs hd,
    F.2.2 p (by omega) hp16]

end Loanr.Proofs.PayoutFrame

#print axioms Loanr.Proofs.PayoutFrame.payout_read
