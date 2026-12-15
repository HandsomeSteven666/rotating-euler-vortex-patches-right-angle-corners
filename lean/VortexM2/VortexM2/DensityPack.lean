import VortexM2.DensityEngine

namespace VortexM2.Density
open Wall (Poly)

def half : ℤ := 2^1791
def radix : ℤ := 2*half

def pack : Poly → ℤ
  | [] => 0
  | a::p => a+radix*pack p

def last (v : ℤ) := (v+half)%radix-half
def high (v : ℤ) := (v-last v)/radix

def extract : ℕ → ℤ → ℤ
  | 0, v => if v = 0 then 0 else radix
  | n+1, v => ((last v).natAbs:ℤ) + extract n (high v)

def compute : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::c, x, y => a*44^(c.length+1)*x + compute c y ((2*radix-86)*y - 1936*x)

def price : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::c, x, y => (a.natAbs:ℤ)*44^(c.length+1)*x + price c y (88*y+1936*x)

def raw (A H : Poly) :=
  let p := compute A 1 (radix-43)
  let q := den A - (1+radix)*p
  ((den A)^2 + q*q)*pack H - unit*88^2*(p*p)

def cost (A H : Poly) :=
  let p := price A 1 44
  let q := den A + 2*p
  ((den A)^2 + q*q)*mass H + unit*88^2*(p*p)

def test (A H : Poly) := decide (cost A H < half) &&
  decide (extract 224 (raw A H) ≤ 1000*(den A)^2)

end VortexM2.Density
