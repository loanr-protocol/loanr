/-
  Account layouts. All fields are little-endian u64 unless noted.

  Market (216 bytes)
    [0]    magic
    [8]    PDA bump (u8)
    [16]   last accrual unix time
    [24]   vault authority PDA (32)
    [56]   SOL vault (32)
    [88]   USDC vault (32)
    [120]  SOL reserve (48)
    [168]  USDC reserve (48)

  Reserve (48 bytes, inside the market)
    [0]  cash held by the vault
    [8]  total borrowed, including accrued interest
    [16] protocol reserve (kept in the pool, never withdrawable)
    [24] total supply shares
    [32] borrow index (INDEX_ONE = 1.0)
    [40] unused, zero

  Position (128 bytes, one per owner per market)
    [0]   magic
    [8]   owner (32)
    [40]  market (32)
    [72]  SOL supply shares
    [80]  USDC supply shares
    [88]  SOL debt principal, [96] SOL debt index snapshot
    [104] USDC debt principal, [112] USDC debt index snapshot
    [120] unused, zero
-/
import LeanSVM

namespace Loanr.Layout

abbrev MARKET_SIZE  : UInt64 := 216
abbrev MARKET_MAGIC : UInt64 := 0x314b52414d524e4c  -- "LNRMARK1"
abbrev M_MAGIC      : UInt64 := 0
abbrev M_BUMP       : UInt64 := 8
abbrev M_LAST_TS    : UInt64 := 16
abbrev M_AUTHORITY  : UInt64 := 24
abbrev M_SOL_VAULT  : UInt64 := 56
abbrev M_USDC_VAULT : UInt64 := 88
abbrev M_RESERVES   : UInt64 := 120
abbrev RESERVE_SIZE : UInt64 := 48

abbrev R_CASH     : UInt64 := 0
abbrev R_BORROWS  : UInt64 := 8
abbrev R_RESERVES : UInt64 := 16
abbrev R_SHARES   : UInt64 := 24
abbrev R_INDEX    : UInt64 := 32

abbrev POS_SIZE  : UInt64 := 128
abbrev POS_MAGIC : UInt64 := 0x31534f50524e4c  -- "LNRPOS1"
abbrev P_MAGIC   : UInt64 := 0
abbrev P_OWNER   : UInt64 := 8
abbrev P_MARKET  : UInt64 := 40
abbrev P_SHARES  : UInt64 := 72
abbrev P_DEBT    : UInt64 := 88

/-- Offset of reserve fields for asset a (0 or 1). -/
@[inline] def reserveOff (a : UInt8) : UInt64 := M_RESERVES + a.toUInt64 * RESERVE_SIZE
@[inline] def vaultOff (a : UInt8) : UInt64 := if a == 0 then M_SOL_VAULT else M_USDC_VAULT
@[inline] def posSharesOff (a : UInt8) : UInt64 := P_SHARES + a.toUInt64 * 8
@[inline] def posDebtOff (a : UInt8) : UInt64 := P_DEBT + a.toUInt64 * 16
@[inline] def posSnapOff (a : UInt8) : UInt64 := P_DEBT + a.toUInt64 * 16 + 8

/-- Seed tag for the vault authority PDA: ["auth", market, bump]. -/
abbrev AUTH_TAG : UInt32 := 0x68747561

/-! SPL Token account (165 bytes) fields used by the program. -/
abbrev TOKEN_ACCOUNT_SIZE : UInt64 := 165
abbrev TA_MINT       : UInt64 := 0
abbrev TA_OWNER      : UInt64 := 32
abbrev TA_AMOUNT     : UInt64 := 64
abbrev TA_DELEGATE   : UInt64 := 72
abbrev TA_STATE      : UInt64 := 108
abbrev TA_CLOSE_AUTH : UInt64 := 129

/-! Pyth PriceUpdateV2 with Full verification (134 bytes). -/
abbrev PU_MIN_SIZE    : UInt64 := 133
abbrev PU_VERIFY      : UInt64 := 40   -- enum tag: 1 = Full
abbrev PU_FEED        : UInt64 := 41
abbrev PU_PRICE       : UInt64 := 73
abbrev PU_CONF        : UInt64 := 81
abbrev PU_EXPO        : UInt64 := 89
abbrev PU_PUBLISH     : UInt64 := 93
/-- Exponent the program accepts (both feeds publish with -8). -/
abbrev PU_EXPO_EXPECTED : UInt32 := 0xFFFFFFF8

end Loanr.Layout
