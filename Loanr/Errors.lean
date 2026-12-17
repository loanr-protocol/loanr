import LeanSVM

namespace Loanr.Errors
open LeanSVM

abbrev badAsset        : UInt64 := Err.custom 1
abbrev badMint         : UInt64 := Err.custom 2
abbrev badVault        : UInt64 := Err.custom 3
abbrev badPriceOwner   : UInt64 := Err.custom 4
abbrev badPriceFormat  : UInt64 := Err.custom 5
abbrev wrongFeed       : UInt64 := Err.custom 6
abbrev stalePrice      : UInt64 := Err.custom 7
abbrev priceUncertain  : UInt64 := Err.custom 8
abbrev overBorrowLimit : UInt64 := Err.custom 9
abbrev notLiquidatable : UInt64 := Err.custom 10
abbrev repayTooLarge   : UInt64 := Err.custom 11
abbrev notEnoughCash   : UInt64 := Err.custom 12
abbrev depositCapHit   : UInt64 := Err.custom 13
abbrev zeroAmount      : UInt64 := Err.custom 14
abbrev wrongMarket     : UInt64 := Err.custom 15
abbrev notOwner        : UInt64 := Err.custom 16
abbrev sameAsset       : UInt64 := Err.custom 17
abbrev badClock        : UInt64 := Err.custom 18
abbrev badAuthority    : UInt64 := Err.custom 19

end Loanr.Errors
