/-
  loanr: a SOL/USDC lending market.

  Supply SOL or USDC to earn interest. Borrow either asset against what you
  supplied. Rates follow one fixed utilization curve (Loanr.Params.borrowRateBps).
  Prices come from Pyth. Positions past the liquidation threshold can be repaid
  by anyone, who takes collateral plus a fixed bonus.

  Instructions (first byte):
    0 InitMarket   1 Deposit   2 Withdraw   3 Borrow   4 Repay   5 Liquidate
  There is no other instruction. No account holds an admin or authority key,
  and no instruction writes any risk parameter.
-/
import LeanSVM
import Loanr.Params
import Loanr.Ids
import Loanr.Layout
import Loanr.Errors
import Loanr.MathOps
import Loanr.Oracle

namespace Loanr.Program
open LeanSVM LeanSVM.Math LeanSVM.CPI
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.MathOps Loanr.Oracle

/-! ## Small helpers -/

@[inline] def rd (acc : AccountView) (off : UInt64) : SolanaM UInt64 := AccountView.readDataU64 acc off
@[inline] def wr (acc : AccountView) (off v : UInt64) : SolanaM Unit := AccountView.writeDataU64 acc off v

@[inline] def satSub (a b : UInt64) : UInt64 := if a >= b then a - b else 0

/-- Current unix time from the Clock sysvar. -/
@[noinline] def unixNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let t ← loadU64 buf 32
  SolanaM.require (t < 0x4000000000000000) Errors.badClock
  return t

@[inline] def checkAsset (a : UInt8) : SolanaM Unit :=
  SolanaM.require (a == ASSET_SOL || a == ASSET_USDC) Errors.badAsset

/-- The mint for asset a must be the fixed wrapped SOL or USDC mint. -/
@[inline] def checkMint (mint : AccountView) (a : UInt8) : SolanaM Unit := do
  let ok ← if a == ASSET_SOL then keyIs (AccountView.keyPtr mint) WSOL_W0 WSOL_W1 WSOL_W2 WSOL_W3
           else keyIs (AccountView.keyPtr mint) USDC_W0 USDC_W1 USDC_W2 USDC_W3
  SolanaM.require ok Errors.badMint

/-- Supplied value of a reserve that belongs to suppliers: cash + borrows - reserve. -/
@[noinline] def totalAssets (market : AccountView) (a : UInt8) : SolanaM UInt64 := do
  let r := reserveOff a
  let cash ← rd market (r + R_CASH)
  let bor  ← rd market (r + R_BORROWS)
  let res  ← rd market (r + R_RESERVES)
  let gross ← checkedAdd64 cash bor
  return satSub gross res

/-- Utilization in bps: borrows / supplied, capped at 100%. -/
@[noinline] def utilizationBps (borrows assets : UInt64) : SolanaM UInt64 := do
  if assets == 0 || borrows == 0 then return 0
  else if borrows >= assets then return BPS
  else mulDivDown borrows BPS assets

/-! ## Interest -/

/-- Accrue interest on reserve a from lastTs to now along the fixed curve. -/
@[noinline] def accrueReserve (market : AccountView) (a : UInt8) (lastTs now : UInt64) : SolanaM Unit := do
  let r := reserveOff a
  let bor ← rd market (r + R_BORROWS)
  if now > lastTs && bor > 0 then
    let idx ← rd market (r + R_INDEX)
    let assets ← totalAssets market a
    let util ← utilizationBps bor assets
    let rate := borrowRateBps util
    let dIdx ← mulDivDown idx (rate * (now - lastTs)) (BPS * SECONDS_PER_YEAR)
    let newIdx ← checkedAdd64 idx dIdx
    let newBor ← mulDivDown bor newIdx idx
    let interest := newBor - bor
    let toReserve ← mulDivDown interest RESERVE_FACTOR_BPS BPS
    let res ← rd market (r + R_RESERVES)
    let newRes ← checkedAdd64 res toReserve
    wr market (r + R_INDEX) newIdx
    wr market (r + R_BORROWS) newBor
    wr market (r + R_RESERVES) newRes
  else
    return ()

/-- Accrue both reserves and stamp the market with now. -/
@[noinline] def accrueAll (market : AccountView) (now : UInt64) : SolanaM Unit := do
  let lastTs ← rd market M_LAST_TS
  accrueReserve market 0 lastTs now
  accrueReserve market 1 lastTs now
  if now > lastTs then wr market M_LAST_TS now else return ()

/-- Bring a position's debt in asset a up to the current borrow index. -/
@[noinline] def refreshDebt (market pos : AccountView) (a : UInt8) : SolanaM Unit := do
  let idx  ← rd market (reserveOff a + R_INDEX)
  let debt ← rd pos (posDebtOff a)
  let snap ← rd pos (posSnapOff a)
  if debt == 0 || snap == 0 || snap >= idx then
    wr pos (posSnapOff a) idx
  else
    let newDebt ← mulDivUp debt idx snap
    wr pos (posDebtOff a) newDebt
    wr pos (posSnapOff a) idx

/-- Clear a position's debt in asset a against the reserve: reserve first,
    then suppliers (lower share value). Only called for positions with no
    collateral left. -/
@[noinline] def writeOffDebt (market pos : AccountView) (a : UInt8) : SolanaM Unit := do
  let debt ← rd pos (posDebtOff a)
  if debt == 0 then return ()
  else
    let r := reserveOff a
    let res ← rd market (r + R_RESERVES)
    let absorbed := if res >= debt then debt else res
    wr market (r + R_RESERVES) (res - absorbed)
    wr market (r + R_BORROWS) (satSub (← rd market (r + R_BORROWS)) debt)
    wr pos (posDebtOff a) 0

/-! ## Account checks -/

@[noinline] def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← rd market M_MAGIC) == MARKET_MAGIC) Err.uninitializedAccount

/-- Check a position account. If it is fresh (all zero), open it for owner. -/
@[noinline] def openOrCheckPosition (pos market owner : AccountView) (progId : Ptr) (mayOpen : Bool) : SolanaM Unit := do
  AccountView.requireNonDup pos
  SolanaM.require (← AccountView.isWritable pos) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pos) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pos) == POS_SIZE) Err.invalidAccountData
  let magic ← rd pos P_MAGIC
  if magic == 0 && mayOpen then
    zeroWords (AccountView.dataPtr pos) 0 (POS_SIZE >>> 3)
    wr pos P_MAGIC POS_MAGIC
    pubkeyCopy (AccountView.dataPtr pos + P_OWNER) (AccountView.keyPtr owner)
    pubkeyCopy (AccountView.dataPtr pos + P_MARKET) (AccountView.keyPtr market)
    wr pos (posSnapOff 0) (← rd market (reserveOff 0 + R_INDEX))
    wr pos (posSnapOff 1) (← rd market (reserveOff 1 + R_INDEX))
  else
    SolanaM.require (magic == POS_MAGIC) Err.uninitializedAccount
    SolanaM.require (← pubkeyEq (AccountView.dataPtr pos + P_MARKET) (AccountView.keyPtr market)) Errors.wrongMarket

@[inline] def requireOwner (pos owner : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pos + P_OWNER) (AccountView.keyPtr owner)) Errors.notOwner

/-- Mint, vault and the other token account for asset a. -/
@[noinline] def checkTokenAccounts (market mint vault other tokenProg : AccountView) (a : UInt8) : SolanaM Unit := do
  AccountView.requireNonDup mint
  AccountView.requireNonDup vault
  AccountView.requireNonDup other
  AccountView.requireNonDup tokenProg
  checkTokenProg tokenProg
  checkMint mint a
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + vaultOff a) (AccountView.keyPtr vault)) Errors.badVault
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr other) (AccountView.keyPtr vault))) Errors.badVault

@[inline] def checkAuthority (market auth : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup auth
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + M_AUTHORITY) (AccountView.keyPtr auth)) Errors.badAuthority

/-! ## Valuation -/

/-- Supply shares to underlying amount (rounded down). -/
@[noinline] def sharesToAmount (market : AccountView) (a : UInt8) (shares : UInt64) : SolanaM UInt64 := do
  let total ← rd market (reserveOff a + R_SHARES)
  if shares == 0 || total == 0 then return 0
  else
    let assets ← totalAssets market a
    mulDivDown shares assets total

/-- USD value (1e8 scale) of amount base units of asset a at price (1e8 scale). -/
@[inline] def usdValue (a : UInt8) (amount price : UInt64) : SolanaM UInt64 :=
  mulDivDown amount price (unit a)

/-- Position values: (debt value, borrow limit value, liquidation limit value).
    Collateral uses cp0/cp1, debt uses dp0/dp1 (prices per asset, 1e8 USD). -/
@[noinline] def positionValues (market pos : AccountView) (cp0 cp1 dp0 dp1 : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64) := do
  let c0 ← sharesToAmount market 0 (← rd pos (posSharesOff 0))
  let c1 ← sharesToAmount market 1 (← rd pos (posSharesOff 1))
  let v0 ← usdValue 0 c0 cp0
  let v1 ← usdValue 1 c1 cp1
  let d0 ← usdValue 0 (← rd pos (posDebtOff 0)) dp0
  let d1 ← usdValue 1 (← rd pos (posDebtOff 1)) dp1
  let debt ← checkedAdd64 d0 d1
  let b0 ← mulDivDown v0 (ltvBps 0) BPS
  let b1 ← mulDivDown v1 (ltvBps 1) BPS
  let l0 ← mulDivDown v0 (liqThresholdBps 0) BPS
  let l1 ← mulDivDown v1 (liqThresholdBps 1) BPS
  let borrowLimit ← checkedAdd64 b0 b1
  let liqLimit ← checkedAdd64 l0 l1
  return (debt, borrowLimit, liqLimit)

/-- After a borrow or withdraw: debt (priced high) must stay within the borrow
    limit (collateral priced low). Skipped when the position has no debt, so
    suppliers without loans never depend on a price. -/
@[noinline] def requireWithinBorrowLimit (market pos pythSol pythUsdc : AccountView) (now : UInt64) : SolanaM Unit := do
  let debt0 ← rd pos (posDebtOff 0)
  let debt1 ← rd pos (posDebtOff 1)
  if debt0 == 0 && debt1 == 0 then return ()
  else
    let (p0, k0) ← readPrice pythSol 0 now
    let (p1, k1) ← readPrice pythUsdc 1 now
    let lo0 := p0 - k0
    let lo1 := p1 - k1
    let hi0 ← checkedAdd64 p0 k0
    let hi1 ← checkedAdd64 p1 k1
    let (debt, borrowLimit, _) ← positionValues market pos lo0 lo1 hi0 hi1
    SolanaM.require (debt <= borrowLimit) Errors.overBorrowLimit

/-- Withdraw step: burn req supply shares of asset a from the position (u64 max =
    all) and return the amount they are worth, rounded down. Fails if the position
    holds fewer shares or the reserve's cash cannot cover the amount. -/
@[noinline] def takeShares (market pos : AccountView) (a : UInt8) (req : UInt64) : SolanaM UInt64 := do
  let held ← rd pos (posSharesOff a)
  let shares := if req == ALL then held else req
  SolanaM.require (shares > 0 && shares <= held) Errors.repayTooLarge
  let amount ← sharesToAmount market a shares
  SolanaM.require (amount > 0) Errors.zeroAmount
  let r := reserveOff a
  let cash ← rd market (r + R_CASH)
  SolanaM.require (amount <= cash) Errors.notEnoughCash
  wr pos (posSharesOff a) (held - shares)
  wr market (r + R_SHARES) (← checkedSub64 (← rd market (r + R_SHARES)) shares)
  wr market (r + R_CASH) (cash - amount)
  return amount

/-- Liquidation gate: the position's debt, at the Pyth prices, must be above its
    liquidation limit. Returns the two prices (SOL, USDC). -/
@[noinline] def requireLiquidatable (market pos pythSol pythUsdc : AccountView) (now : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let (p0, _) ← readPrice pythSol 0 now
  let (p1, _) ← readPrice pythUsdc 1 now
  let (debtValue, _, liqLimit) ← positionValues market pos p0 p1 p0 p1
  SolanaM.require (debtValue > liqLimit) Errors.notLiquidatable
  return (p0, p1)

/-! ## Handlers -/

/-- 0 InitMarket. Accounts: market, authority PDA, SOL vault, USDC vault,
    SOL mint, USDC mint, token program. Data: [0, bump].
    Vaults must be empty classic SPL token accounts owned by the PDA with no
    delegate or close authority. The PDA is proven by a zero-amount signed
    transfer on each vault. -/
@[noinline] def checkVault (vault mint auth : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← keyIs (AccountView.ownerPtr vault) TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3) Errors.badVault
  SolanaM.require ((← AccountView.dataLen vault) == TOKEN_ACCOUNT_SIZE) Errors.badVault
  let d := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (d + TA_MINT) (AccountView.keyPtr mint)) Errors.badVault
  SolanaM.require (← pubkeyEq (d + TA_OWNER) (AccountView.keyPtr auth)) Errors.badVault
  SolanaM.require ((← loadU64 d TA_AMOUNT) == 0) Errors.badVault
  SolanaM.require ((← loadU32 d TA_DELEGATE) == 0) Errors.badVault
  SolanaM.require ((← loadU8 d TA_STATE) == 1) Errors.badVault
  SolanaM.require ((← loadU32 d TA_CLOSE_AUTH) == 0) Errors.badVault

@[noinline] def handleInit (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let market    := a0
  let auth      ← AccountView.nextCursor market
  let solVault  ← AccountView.nextCursor auth
  let usdcVault ← AccountView.nextCursor solVault
  let solMint   ← AccountView.nextCursor usdcVault
  let usdcMint  ← AccountView.nextCursor solMint
  let tokenProg ← AccountView.nextCursor usdcMint
  AccountView.requireNonDup market
  AccountView.requireNonDup auth
  AccountView.requireNonDup solMint
  AccountView.requireNonDup usdcMint
  AccountView.requireNonDup tokenProg
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← rd market M_MAGIC) == 0) Err.accountAlreadyInitialized
  checkTokenProg tokenProg
  checkMint solMint 0
  checkMint usdcMint 1
  checkVault solVault solMint auth
  checkVault usdcVault usdcMint auth
  let bump ← loadU8 ix 1
  -- Proves auth = PDA(["auth", market, bump]) for this program: the runtime only
  -- grants the signature if the seeds derive auth.
  tokenTransferCheckedSigned tokenProg solVault solMint solVault auth 0 SOL_DECIMALS
    AUTH_TAG (AccountView.keyPtr market) bump
  tokenTransferCheckedSigned tokenProg usdcVault usdcMint usdcVault auth 0 USDC_DECIMALS
    AUTH_TAG (AccountView.keyPtr market) bump
  let now ← unixNow
  zeroWords (AccountView.dataPtr market) 0 (MARKET_SIZE >>> 3)
  wr market M_MAGIC MARKET_MAGIC
  AccountView.writeDataU8 market M_BUMP bump
  wr market M_LAST_TS now
  pubkeyCopy (AccountView.dataPtr market + M_AUTHORITY) (AccountView.keyPtr auth)
  pubkeyCopy (AccountView.dataPtr market + M_SOL_VAULT) (AccountView.keyPtr solVault)
  pubkeyCopy (AccountView.dataPtr market + M_USDC_VAULT) (AccountView.keyPtr usdcVault)
  wr market (reserveOff 0 + R_INDEX) INDEX_ONE
  wr market (reserveOff 1 + R_INDEX) INDEX_ONE

/-- 1 Deposit. Accounts: user (signer), market, position, mint, vault,
    user token account, token program. Data: [1, asset, amount u64]. -/
@[noinline] def handleDeposit (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  let user      := a0
  let market    ← AccountView.nextCursor user
  let pos       ← AccountView.nextCursor market
  let mint      ← AccountView.nextCursor pos
  let vault     ← AccountView.nextCursor mint
  let userTok   ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor userTok
  AccountView.requireNonDup user
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  let a ← loadU8 ix 1
  checkAsset a
  let amount ← loadU64 ix 2
  SolanaM.require (amount > 0) Errors.zeroAmount
  checkMarket market progId
  checkTokenAccounts market mint vault userTok tokenProg a
  let now ← unixNow
  accrueAll market now
  openOrCheckPosition pos market user progId true
  requireOwner pos user
  -- collateral and debt never sit in the same asset within one position
  SolanaM.require ((← rd pos (posDebtOff a)) == 0) Errors.sameAsset
  let r := reserveOff a
  let totalShares ← rd market (r + R_SHARES)
  let assets ← totalAssets market a
  let newAssets ← checkedAdd64 assets amount
  SolanaM.require (newAssets <= depositCap a) Errors.depositCapHit
  let shares ← if totalShares == 0 then pure amount
               else do
                 SolanaM.require (assets > 0) Err.invalidAccountData
                 mulDivDown amount totalShares assets
  SolanaM.require (shares > 0) Errors.zeroAmount
  tokenTransferChecked tokenProg userTok mint vault user amount (decimals a)
  wr market (r + R_CASH) (← checkedAdd64 (← rd market (r + R_CASH)) amount)
  wr market (r + R_SHARES) (← checkedAdd64 totalShares shares)
  wr pos (posSharesOff a) (← checkedAdd64 (← rd pos (posSharesOff a)) shares)

/-- 2 Withdraw. Accounts: user (signer), market, position, authority PDA, mint,
    vault, user token account, token program, Pyth SOL/USD, Pyth USDC/USD.
    Data: [2, asset, shares u64] (u64 max = all shares). -/
@[noinline] def handleWithdraw (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  let user      := a0
  let market    ← AccountView.nextCursor user
  let pos       ← AccountView.nextCursor market
  let auth      ← AccountView.nextCursor pos
  let mint      ← AccountView.nextCursor auth
  let vault     ← AccountView.nextCursor mint
  let userTok   ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor userTok
  let pythSol   ← AccountView.nextCursor tokenProg
  let pythUsdc  ← AccountView.nextCursor pythSol
  AccountView.requireNonDup user
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  let a ← loadU8 ix 1
  checkAsset a
  let req ← loadU64 ix 2
  SolanaM.require (req > 0) Errors.zeroAmount
  checkMarket market progId
  checkAuthority market auth
  checkTokenAccounts market mint vault userTok tokenProg a
  let now ← unixNow
  accrueAll market now
  openOrCheckPosition pos market user progId false
  requireOwner pos user
  refreshDebt market pos 0
  refreshDebt market pos 1
  let amount ← takeShares market pos a req
  requireWithinBorrowLimit market pos pythSol pythUsdc now
  let bump ← AccountView.readDataU8 market M_BUMP
  tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
    AUTH_TAG (AccountView.keyPtr market) bump

/-- 3 Borrow. Accounts as Withdraw. Data: [3, asset, amount u64]. -/
@[noinline] def handleBorrow (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  let user      := a0
  let market    ← AccountView.nextCursor user
  let pos       ← AccountView.nextCursor market
  let auth      ← AccountView.nextCursor pos
  let mint      ← AccountView.nextCursor auth
  let vault     ← AccountView.nextCursor mint
  let userTok   ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor userTok
  let pythSol   ← AccountView.nextCursor tokenProg
  let pythUsdc  ← AccountView.nextCursor pythSol
  AccountView.requireNonDup user
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  let a ← loadU8 ix 1
  checkAsset a
  let amount ← loadU64 ix 2
  SolanaM.require (amount > 0) Errors.zeroAmount
  checkMarket market progId
  checkAuthority market auth
  checkTokenAccounts market mint vault userTok tokenProg a
  let now ← unixNow
  accrueAll market now
  openOrCheckPosition pos market user progId false
  requireOwner pos user
  refreshDebt market pos 0
  refreshDebt market pos 1
  SolanaM.require ((← rd pos (posSharesOff a)) == 0) Errors.sameAsset
  let r := reserveOff a
  let cash ← rd market (r + R_CASH)
  SolanaM.require (amount <= cash) Errors.notEnoughCash
  wr pos (posDebtOff a) (← checkedAdd64 (← rd pos (posDebtOff a)) amount)
  wr market (r + R_BORROWS) (← checkedAdd64 (← rd market (r + R_BORROWS)) amount)
  wr market (r + R_CASH) (cash - amount)
  requireWithinBorrowLimit market pos pythSol pythUsdc now
  let bump ← AccountView.readDataU8 market M_BUMP
  tokenTransferCheckedSigned tokenProg vault mint userTok auth amount (decimals a)
    AUTH_TAG (AccountView.keyPtr market) bump

/-- 4 Repay. Accounts: payer (signer), market, position, mint, vault, payer
    token account, token program. Anyone may repay any position.
    Data: [4, asset, amount u64] (capped at the debt; u64 max = all). -/
@[noinline] def handleRepay (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  let payer     := a0
  let market    ← AccountView.nextCursor payer
  let pos       ← AccountView.nextCursor market
  let mint      ← AccountView.nextCursor pos
  let vault     ← AccountView.nextCursor mint
  let payerTok  ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor payerTok
  AccountView.requireNonDup payer
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  let a ← loadU8 ix 1
  checkAsset a
  let req ← loadU64 ix 2
  SolanaM.require (req > 0) Errors.zeroAmount
  checkMarket market progId
  checkTokenAccounts market mint vault payerTok tokenProg a
  let now ← unixNow
  accrueAll market now
  openOrCheckPosition pos market payer progId false
  refreshDebt market pos a
  let debt ← rd pos (posDebtOff a)
  let pay := if req >= debt then debt else req
  SolanaM.require (pay > 0) Errors.zeroAmount
  tokenTransferChecked tokenProg payerTok mint vault payer pay (decimals a)
  let r := reserveOff a
  wr pos (posDebtOff a) (debt - pay)
  wr market (r + R_BORROWS) (satSub (← rd market (r + R_BORROWS)) pay)
  wr market (r + R_CASH) (← checkedAdd64 (← rd market (r + R_CASH)) pay)

/-- Write off debt left on a position that has no collateral in either
    reserve. The reserve absorbs the loss first; any rest is shared by that
    reserve's suppliers through a lower share value. -/
@[noinline] def writeOffIfEmpty (market pos : AccountView) : SolanaM Unit := do
  let s0 ← rd pos (posSharesOff 0)
  let s1 ← rd pos (posSharesOff 1)
  if s0 == 0 && s1 == 0 then
    writeOffDebt market pos 0
    writeOffDebt market pos 1
  else
    return ()

/-- 5 Liquidate. Accounts: liquidator (signer), market, position, liquidator
    position, debt mint, debt vault, liquidator debt token account, token
    program, Pyth SOL/USD, Pyth USDC/USD.
    Data: [5, debt asset, collateral asset, repay amount u64].
    Only positions whose debt is above the liquidation limit qualify. The
    liquidator repays up to CLOSE_FACTOR of the debt and receives supply shares
    of the collateral reserve worth the repaid value plus the collateral
    asset's bonus. Shares move between positions, so this works even when the
    collateral reserve's cash is fully lent out; the liquidator withdraws the
    shares like any supplier. -/
@[noinline] def handleLiquidate (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 11) Err.invalidInstructionData
  let liq       := a0
  let market    ← AccountView.nextCursor liq
  let pos       ← AccountView.nextCursor market
  let liqPos    ← AccountView.nextCursor pos
  let dMint     ← AccountView.nextCursor liqPos
  let dVault    ← AccountView.nextCursor dMint
  let liqDTok   ← AccountView.nextCursor dVault
  let tokenProg ← AccountView.nextCursor liqDTok
  let pythSol   ← AccountView.nextCursor tokenProg
  let pythUsdc  ← AccountView.nextCursor pythSol
  AccountView.requireNonDup liq
  SolanaM.require (← AccountView.isSigner liq) Err.missingRequiredSignature
  let da ← loadU8 ix 1
  let ca ← loadU8 ix 2
  checkAsset da
  checkAsset ca
  SolanaM.require (da != ca) Errors.sameAsset
  let repayReq ← loadU64 ix 3
  SolanaM.require (repayReq > 0) Errors.zeroAmount
  checkMarket market progId
  checkTokenAccounts market dMint dVault liqDTok tokenProg da
  let now ← unixNow
  accrueAll market now
  openOrCheckPosition pos market liq progId false
  openOrCheckPosition liqPos market liq progId true
  requireOwner liqPos liq
  refreshDebt market pos 0
  refreshDebt market pos 1
  refreshDebt market liqPos ca
  -- the liquidator's position follows the same rule: no debt in an asset it supplies
  SolanaM.require ((← rd liqPos (posDebtOff ca)) == 0) Errors.sameAsset
  let (p0, p1) ← requireLiquidatable market pos pythSol pythUsdc now
  let debt ← rd pos (posDebtOff da)
  let closeMax ← mulDivDown debt CLOSE_FACTOR_BPS BPS
  let maxRepay := if closeMax == 0 then debt else closeMax
  SolanaM.require (repayReq <= maxRepay) Errors.repayTooLarge
  let dPrice := if da == ASSET_SOL then p0 else p1
  let cPrice := if ca == ASSET_SOL then p0 else p1
  let repayUsd ← usdValue da repayReq dPrice
  let seizeUsd ← mulDivDown repayUsd (BPS + liqBonusBps ca) BPS
  let seizeWanted ← mulDivDown seizeUsd (unit ca) cPrice
  let cr := reserveOff ca
  let totalShares ← rd market (cr + R_SHARES)
  let assets ← totalAssets market ca
  SolanaM.require (totalShares > 0 && assets > 0) Errors.notLiquidatable
  let held ← rd pos (posSharesOff ca)
  -- rounded down: the liquidator never gets more than the bonus allows
  let sharesWanted ← mulDivDown seizeWanted totalShares assets
  let shares := if sharesWanted <= held then sharesWanted else held
  SolanaM.require (shares > 0) Errors.zeroAmount
  -- debt side: the repaid tokens enter the debt reserve
  let dr := reserveOff da
  wr pos (posDebtOff da) (debt - repayReq)
  wr market (dr + R_BORROWS) (satSub (← rd market (dr + R_BORROWS)) repayReq)
  wr market (dr + R_CASH) (← checkedAdd64 (← rd market (dr + R_CASH)) repayReq)
  -- collateral side: shares move from the position to the liquidator
  wr pos (posSharesOff ca) (held - shares)
  wr liqPos (posSharesOff ca) (← checkedAdd64 (← rd liqPos (posSharesOff ca)) shares)
  writeOffIfEmpty market pos
  tokenTransferChecked tokenProg liqDTok dMint dVault liq repayReq (decimals da)

/-! ## Entrypoint: the only paths into the program -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleInit a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    handleWithdraw a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    handleBorrow a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleRepay a0 progId ix.ptr ix.len
  else if op == 5 then
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    handleLiquidate a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Loanr.Program
