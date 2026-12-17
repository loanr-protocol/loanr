/-
  Pyth price reads. A price is a PriceUpdateV2 account posted by the Pyth
  receiver program in the same or an earlier transaction (pull model). The
  program accepts it only if every check below passes; otherwise the whole
  instruction fails.
-/
import LeanSVM
import Loanr.Params
import Loanr.Ids
import Loanr.Layout
import Loanr.Errors
import Loanr.MathOps

namespace Loanr.Oracle
open LeanSVM
open Loanr.Params Loanr.Ids Loanr.Layout Loanr.MathOps

/-- Compare 32 bytes at p with four constant words. -/
@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a0 ← loadU64 p 0
  let a1 ← loadU64 p 8
  let a2 ← loadU64 p 16
  let a3 ← loadU64 p 24
  return a0 == w0 && a1 == w1 && a2 == w2 && a3 == w3

/-- Is the 32-byte feed id at p the fixed feed for asset a? -/
@[inline] def feedIs (p : Ptr) (a : UInt8) : SolanaM Bool :=
  if a == ASSET_SOL then keyIs p FEED_SOL_W0 FEED_SOL_W1 FEED_SOL_W2 FEED_SOL_W3
  else keyIs p FEED_USDC_W0 FEED_USDC_W1 FEED_USDC_W2 FEED_USDC_W3

/-- Read and check the Pyth price for asset a at unix time now.
    Checks: owner is the Pyth receiver, size, discriminator, Full verification,
    feed id, exponent -8, price > 0, publish time within MAX_PRICE_AGE_SECS of now,
    confidence <= MAX_CONF_BPS of price. Returns (price, conf), both scaled 1e8 USD. -/
@[noinline] def readPrice (acc : AccountView) (a : UInt8) (now : UInt64) : SolanaM (UInt64 × UInt64) := do
  AccountView.requireNonDup acc
  SolanaM.require (← keyIs (AccountView.ownerPtr acc)
    PYTH_RECEIVER_W0 PYTH_RECEIVER_W1 PYTH_RECEIVER_W2 PYTH_RECEIVER_W3) Errors.badPriceOwner
  SolanaM.require ((← AccountView.dataLen acc) >= PU_MIN_SIZE) Errors.badPriceFormat
  let d := AccountView.dataPtr acc
  SolanaM.require ((← loadU64 d 0) == PRICE_UPDATE_DISC) Errors.badPriceFormat
  SolanaM.require ((← loadU8 d PU_VERIFY) == 1) Errors.badPriceFormat
  SolanaM.require (← feedIs (d + PU_FEED) a) Errors.wrongFeed
  SolanaM.require ((← loadU32 d PU_EXPO) == PU_EXPO_EXPECTED) Errors.badPriceFormat
  let price ← loadU64 d PU_PRICE
  let conf  ← loadU64 d PU_CONF
  let pub   ← loadU64 d PU_PUBLISH
  -- price is an i64: must be positive
  SolanaM.require (price > 0 && price < 0x8000000000000000) Errors.badPriceFormat
  -- publish time is an i64: must be positive and close to now
  SolanaM.require (pub < 0x8000000000000000) Errors.stalePrice
  SolanaM.require (pub + MAX_PRICE_AGE_SECS >= now) Errors.stalePrice
  SolanaM.require (pub <= now + MAX_PRICE_AGE_SECS) Errors.stalePrice
  let maxConf ← mulDivDown price MAX_CONF_BPS BPS
  SolanaM.require (conf <= maxConf) Errors.priceUncertain
  return (price, conf)

end Loanr.Oracle
