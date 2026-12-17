/-
  loanr proofs, part 20a: what Liquidate's last two steps (writeOffIfEmpty, then the
  liquidator's transfer in) leave unchanged, source level.
-/
import LoanrProofs.Liquidate
import LoanrProofs.WriteOffFrame
import LoanrProofs.CpiFrame

namespace Loanr.Proofs.LiquidatePost
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Program
open Loanr.Proofs.Solvency Loanr.Proofs.WriteOff Loanr.Proofs.WriteOffFrame Loanr.Proofs.CpiFrame

/-- The preconditions of lean-svm's compiled user-signed transferChecked spec at the CPI
    state s (CPI handler acts like the real SPL Token program, account bounds, distinct
    token accounts). -/
def TransferInPre (s : SvmState) (tokProg source mint dest authority : AccountView) : Prop :=
  ∃ (progId : Pubkey) (hCpi : VerifyCpiHandler), CpiPolicyAgave progId hCpi ∧ s.cpiHandler = hCpi ∧
    376 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64 ∧ accKey s tokProg = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ source.toNat ∧
    source.toNat + 88 + (s.readU64 (source + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dest.toNat ∧
    dest.toNat + 88 + (s.readU64 (dest + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mint.toNat ∧ mint.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authority.toNat ∧ authority.toNat + 88 < 2 ^ 64 ∧
    accKey s source ≠ accKey s dest ∧ spansDisjoint source 253 dest 253


set_option maxHeartbeats 4000000 in
/-- Any 8-byte read q in account memory that is clear of the two token accounts of the
    transfer is the same after writeOffIfEmpty and the transfer in as before them, provided
    either the position was not empty (so no write-off) or q is clear of the six fields a
    write-off can touch (protocol reserve and borrows of both reserves, both debts). -/
theorem liq_post_read {market pos tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s1 s2 s' : SvmState}
    (hM : market.toNat + 500 < 2 ^ 64) (hP : pos.toNat + 500 < 2 ^ 64)
    (hW : writeOffIfEmpty market pos s1 = .ok () s2)
    (hPre : TransferInPre s2 tokProg src mint dst auth)
    (hT : tokenTransferChecked tokProg src mint dst auth amt dec s2 = .ok () s')
    (q : UInt64) (hq : ACC_MEM_LO.toNat ≤ q.toNat) (hq16 : q.toNat + 16 ≤ 2 ^ 64)
    (hs : q.toNat + 8 ≤ src.toNat ∨ src.toNat + 253 ≤ q.toNat)
    (hd : q.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 253 ≤ q.toNat)
    (hw : ¬ (s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 0)) = 0 ∧
             s1.readU64 (pos + (ABI.accDataOffset + posSharesOff 1)) = 0) ∨
      (Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES))) q ∧
       Apart (market + (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS))) q ∧
       Apart (pos + (ABI.accDataOffset + posDebtOff (0:UInt8))) q ∧
       Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES))) q ∧
       Apart (market + (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS))) q ∧
       Apart (pos + (ABI.accDataOffset + posDebtOff (1:UInt8))) q)) :
    s'.readU64 q = s1.readU64 q := by
  obtain ⟨_, _, hPol, hHand, hSpLo, hSpHi, hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW,
    hMintLo, hMintNW, hAuthLo, hAuthNW, hDistinct, hSlotsDisj⟩ := hPre
  rw [unsigned_transfer_read hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW
    hMintLo hMintNW hAuthLo hAuthNW hDistinct hSlotsDisj hT q hq (by omega) hs hd]
  rcases writeOffIfEmpty_cases hW with ⟨-, rfl⟩ | ⟨z0, z1, u, hw0, hw1⟩
  · rfl
  · rcases hw with hn | ⟨a1, a2, a3, a4, a5, a6⟩
    · exact absurd ⟨z0, z1⟩ hn
    · have b1 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_RESERVES)) 224 (by decide) (by omega)
      have b2 := addr_eq market (ABI.accDataOffset + (reserveOff (0:UInt8) + R_BORROWS)) 216 (by decide) (by omega)
      have b3 := addr_eq pos (ABI.accDataOffset + posDebtOff (0:UInt8)) 176 (by decide) (by omega)
      have b4 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_RESERVES)) 272 (by decide) (by omega)
      have b5 := addr_eq market (ABI.accDataOffset + (reserveOff (1:UInt8) + R_BORROWS)) 264 (by decide) (by omega)
      have b6 := addr_eq pos (ABI.accDataOffset + posDebtOff (1:UInt8)) 192 (by decide) (by omega)
      rw [writeOffDebt_frame hw1 q (by omega) (by omega) (by omega) (by omega) a4 a5 a6,
        writeOffDebt_frame hw0 q (by omega) (by omega) (by omega) (by omega) a1 a2 a3]

end Loanr.Proofs.LiquidatePost

#print axioms Loanr.Proofs.LiquidatePost.liq_post_read
