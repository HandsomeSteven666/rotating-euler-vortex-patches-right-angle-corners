import VortexM2.WallKernel

namespace VortexM2.Density
open Wall (Poly add mul)

def scale : ℤ := 10^31
def unit : ℤ := 10^18

def prod (q : Poly) : Poly → Poly
  | [] => []
  | a::p => add (mul a q) (0::prod q p)

def step (X Y : Poly) := add (add (mul (-86) Y) (0 :: mul 2 Y)) (mul (-1936) X)

def series : Poly → Poly → Poly → Poly
  | [], _, _ => []
  | a::c, X, Y => add (mul (a*44^(c.length+1)) X) (series c Y (step X Y))

def coeff (A : Poly) := series A [1] [-43,1]
def base (A : Poly) := scale * 44^A.length
def den (A : Poly) := 88 * base A
def bottom (A : Poly) :=
  add [den A] (mul (-1) (add (coeff A) (0 :: coeff A)))

def error (A H : Poly) :=
  let q := bottom A
  add (prod (add [(den A)^2] (prod q q)) H)
    (mul (-(unit*88^2)) (prod (coeff A) (coeff A)))

def mass : Poly → ℤ
  | [] => 0
  | a::p => (a.natAbs:ℤ) + mass p

def valid (A H : Poly) : Bool := decide (mass (error A H) ≤ 1000*(den A)^2)

end VortexM2.Density
