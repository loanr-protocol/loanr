/-
  Fixed addresses the program checks against, as four little-endian u64 words.
-/
import LeanSVM

namespace Loanr.Ids

/-- Build target. true = devnet USDC mint, false = mainnet USDC mint. MAINNET BUILD COPY. -/
abbrev DEVNET : Bool := false

-- Pyth receiver program: rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ
abbrev PYTH_RECEIVER_W0 : UInt64 := 0x48a6f752bbfab70c
abbrev PYTH_RECEIVER_W1 : UInt64 := 0x908b019a7d315bbb
abbrev PYTH_RECEIVER_W2 : UInt64 := 0x01fefa744702cb57
abbrev PYTH_RECEIVER_W3 : UInt64 := 0x815838cc98dfc4e6

-- Anchor discriminator of PriceUpdateV2: sha256("account:PriceUpdateV2")[0..8]
abbrev PRICE_UPDATE_DISC : UInt64 := 0xcdf47e9d6323f122

-- Pyth feed id SOL/USD: ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d
abbrev FEED_SOL_W0 : UInt64 := 0xa4eb2cda6f8b0def
abbrev FEED_SOL_W1 : UInt64 := 0x39dad195405da11d
abbrev FEED_SOL_W2 : UInt64 := 0xbcc7c6d08e2f0d2a
abbrev FEED_SOL_W3 : UInt64 := 0x6db580c2c8fa4c0f

-- Pyth feed id USDC/USD: eaa020c61cc479712813461ce153894a96a6c00b21ed0cfc2798d1f9a9e9c94a
abbrev FEED_USDC_W0 : UInt64 := 0x7179c41cc620a0ea
abbrev FEED_USDC_W1 : UInt64 := 0x4a8953e11c461328
abbrev FEED_USDC_W2 : UInt64 := 0xfc0ced210bc0a696
abbrev FEED_USDC_W3 : UInt64 := 0x4ac9e9a9f9d19827

-- Wrapped SOL mint: So11111111111111111111111111111111111111112
abbrev WSOL_W0 : UInt64 := 0x8481abfe57889b06
abbrev WSOL_W1 : UInt64 := 0x35c01846637f68fb
abbrev WSOL_W2 : UInt64 := 0x553beb1adc39c4da
abbrev WSOL_W3 : UInt64 := 0x0100000000f0a098

-- USDC mainnet: EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v
-- USDC devnet:  4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
abbrev USDC_W0 : UInt64 := if DEVNET then 0xf1572191b32c443b else 0x3aaddbbef37afac6
abbrev USDC_W1 : UInt64 := if DEVNET then 0x032d2834013d933a else 0x3174c9ab6af3653d
abbrev USDC_W2 : UInt64 := if DEVNET then 0xf1dba201cdfe5f2b else 0xe4e0f6d2c2e4bbb1
abbrev USDC_W3 : UInt64 := if DEVNET then 0xa72e00df080679b7 else 0x615d2f450302a67c

end Loanr.Ids
