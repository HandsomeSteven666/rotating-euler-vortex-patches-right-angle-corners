import Mathlib.Data.Int.Basic

/-! Integer polynomials in increasing order. On a cell x=(a+u)/n
we multiply by n^length once, then use interval Horner on 0 ≤ u ≤ 1. -/
namespace VortexM2.Wall
abbrev Poly := List ℤ

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | x::p, y::q => (x+y)::add p q

def mul (k : ℤ) (p : Poly) := p.map (k * ·)

def shift (a n : ℕ) : Poly → Poly
  | [] => []
  | x::p =>
    let r := shift a n p
    add [x*(n:ℤ)^(p.length+1)] (add (mul a r) (0::r))

def lo : Poly → ℤ
  | [] => 0
  | x::p => x + min 0 (lo p)

def test (p : Poly) (l : ℤ) (n a : ℕ) : Bool :=
  decide (l*(n:ℤ)^p.length ≤ lo (shift a n p))

def scan (p : Poly) (l : ℤ) (n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => test p l n j && scan p l n j

def degreeMul (i : ℕ) : Poly → Poly
  | [] => []
  | x::p => (i*x)::degreeMul (i+1) p

def slopePoly (p : Poly) := add p (0::degreeMul 0 p)

def unit : ℤ := 10^48
def tick : ℤ := 10^44

structure Pair where
  low : Poly
  high : Poly
  divisor : ℕ

def shape (w : Pair) : Bool :=
  decide (1000 ≤ w.divisor ∧ w.divisor ≤ 10000) &&
  scan w.low (6400*tick) 8 8 &&
  scan (mul (-1) w.high) (-11000*tick) 8 8 &&
  scan (add w.high (mul (-1) w.low)) 0 16 16 &&
  scan (slopePoly w.low) (4000*tick) 8 8 &&
  scan (slopePoly w.high) (4000*tick) 8 8 &&
  test (mul (-1) w.high) (-9620*tick) 1000000 999999

def corner (w : Pair) : Bool :=
  scan w.low (9405*tick) 24 3 &&
  scan w.low (9200*tick) 24 4 &&
  scan (mul (-1) w.high) (-10500*tick) 24 4 &&
  test (mul (-1) w.low) (-10000*tick) 20 0 &&
  test w.high (9920*tick) 20 0

end VortexM2.Wall
