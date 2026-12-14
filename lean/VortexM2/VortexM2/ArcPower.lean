import VortexM2.WallKernel
import VortexM2.Center34Data

namespace VortexM2.Arc
open Wall

/-- Advance one degree in the shifted Chebyshev recurrence, in integers. -/
def advance (p q : Poly) : Poly :=
  add (mul (-1) p) (add (mul (-2) q) (0 :: mul 4 q))

def power : List ℤ → Poly → Poly → Poly
  | [], _, _ => []
  | x::xs, p, q => add (mul x p) (power xs q (advance p q))

/-- The coefficient list is encoded in units of 10⁻²⁸.
The common wall checker operates in units of 10⁻⁴⁸. -/
def factor (a : List ℤ) := add [unit] (0 :: mul (-(10^20)) (power a [1] [-1,2]))

/-- Only a short prefix enters the power basis. The remaining terms
are included with uniform value and derivative estimates. -/
def major (a : List ℤ) (j : ℕ) : ℚ :=
  |(Low.decode a).getD (20+j) 0| * (2+2*((20+j:ℕ):ℚ)^2)

def tailTest (a : List ℤ) : Bool :=
  decide (a.length = 64 ∧ (((Low.decode a).drop 20).map abs).sum ≤ 1/10000 ∧
    ((List.range 44).map (major a)).sum ≤ 26/1000)

def geom (a : List ℤ) : Bool :=
  let q := factor (a.take 20)
  scan q (9251*tick) 12 12 &&
  scan (mul (-1) q) (-11309*tick) 12 12 &&
  scan q (10000*tick) 12 4

def slopeTest (a : List ℤ) : Bool :=
  let f := slopePoly (factor (a.take 20))
  scan f (8050*tick) 12 12 &&
  scan (mul (-1) f) (-11460*tick) 12 12

end VortexM2.Arc
