/-
  loanr proofs, part 42: the vault key check. checkTokenAccounts only succeeds when the vault
  account passed in is the market's stored vault for that asset, and the user's token account
  is a different account.
-/
import LoanrProofs.PreFrames

namespace Loanr.Proofs.VaultKey
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.Oracle Loanr.Program Loanr.MathOps
open Loanr.Proofs.PreFrames

instance checkMint_pure (mint : AccountView) (a : UInt8) : PureOp (checkMint mint a) := by
  unfold checkMint; split <;> infer_instance

/-- The vault passed in has the key stored in the market for asset a, and the other token
    account has a different key. -/
def VaultKeyOK (s : SvmState) (market vault other : AccountView) (a : UInt8) : Prop :=
  readPubkey s (AccountView.dataPtr market + vaultOff a) = readPubkey s (AccountView.keyPtr vault) ∧
  readPubkey s (AccountView.keyPtr other) ≠ readPubkey s (AccountView.keyPtr vault) ∧
  s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE

set_option maxHeartbeats 4000000 in
/-- VK0. A successful checkMarket proves the market account's data length is MARKET_SIZE. -/
theorem checkMarket_len {market : AccountView} {progId : Ptr} {u : Unit} {s s' : SvmState}
    (h : checkMarket market progId s = .ok u s') :
    s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE := by
  unfold checkMarket rd AccountView.readDataU64 at h
  svm_peel_all h
  assumption

/-- VK1. A successful checkMarket and checkTokenAccounts on the same state prove VaultKeyOK
    on it (vault key = market's stored vault, other account's key differs, market data length).
    (Dec 15 2026: the market length conjunct was added for solvency gap 2.) -/
theorem cta_key {market mint vault other tokenProg : AccountView} {a : UInt8} {progId : Ptr} {u0 u : Unit}
    {s s0 s' : SvmState}
    (hm : checkMarket market progId s = .ok u0 s0)
    (h : checkTokenAccounts market mint vault other tokenProg a s = .ok u s') :
    VaultKeyOK s market vault other a := by
  have hl := checkMarket_len hm
  unfold checkTokenAccounts at h
  svm_peel_all h
  obtain ⟨hc2, -⟩ := (require_ok_iff _ _ _ _ _).mp h
  exact ⟨by assumption, by simpa using hc2, hl⟩

end Loanr.Proofs.VaultKey
