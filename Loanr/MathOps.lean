/-
  Rounding helpers. Each is its own function so its scratch buffer stays a
  fixed size in the compiled program.
-/
import LeanSVM

namespace Loanr.MathOps
open LeanSVM

/-- floor(a * b / d) with a 128-bit intermediate; fails if d = 0 or the result overflows. -/
@[noinline] def mulDivDown (a b d : UInt64) : SolanaM UInt64 := Math.mulDiv64 a b d

/-- ceil(a * b / d) with a 128-bit intermediate; fails if d = 0 or the result overflows. -/
@[noinline] def mulDivUp (a b d : UInt64) : SolanaM UInt64 := Math.mulDiv64Ceil a b d

end Loanr.MathOps
