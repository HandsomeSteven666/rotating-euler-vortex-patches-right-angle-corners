import VortexM2.DiskEngine

namespace VortexM2.Atlas
open Wall (Poly mul add)
open Density (scale radix half)

def radius (i : ℕ) : ℤ := if i = 0 ∨ i = 16 then 1 else 3
def center (i : ℕ) : ℤ := 6*i
def offset (i : ℕ) : ℤ := center i - 48

def next (i : ℕ) (X Y : Poly) :=
  add (add (mul (2*offset i) Y) (0 :: mul (2*radius i) Y)) (mul (-2304) X)

def series (i : ℕ) : Poly → Poly → Poly → Poly
  | [], _, _ => []
  | a::p, X, Y => add (mul (a*48^(p.length+1)) X) (series i p Y (next i X Y))

def coeff (A : Poly) (i : ℕ) := series i A [1] [offset i,radius i]
def base (A : Poly) := scale * 48^A.length
def vector (A : Poly) (i : ℕ) :=
  add [96*base A] (add (mul (-center i) (coeff A i)) (0 :: mul (-radius i) (coeff A i)))

def compute (v : ℤ) : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::p, x, y => a*48^(p.length+1)*x + compute v p y (2*v*y - 2304*x)

def price : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::p, x, y => (a.natAbs:ℤ)*48^(p.length+1)*x + price p y (102*y+2304*x)

def raw (A : Poly) (i : ℕ) :=
  let v := offset i + radix*radius i
  96*base A - (center i + radix*radius i)*compute v A 1 v

def cost (A : Poly) := 96*base A + 99*price A 1 51

def cell (A : Poly) (i : ℕ) :=
  let b := Disk.pair 97 (raw A i)
  decide (b.1 < half) && decide (b.1 ≤ 192*base A) &&
    decide (b.2 ≤ 4*radius i*base A)

def test (A : Poly) := decide (cost A < half) && (List.range 17).all (cell A)

end VortexM2.Atlas
