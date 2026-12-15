import VortexM2.AtlasControl
import VortexM2.FineTable

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

def unit : ℕ := 2^232

def offset (u : ℕ) := unit * Fine.scale / (Fine.scale-u)

def fold (u b : ℕ) : List ℕ → ℕ
  | [] => b
  | x::xs => x + ((fold u b xs * u) >>> 384)

def run (c : List ℕ) (z : ℕ) :=
  let u := 48*z
  let b := offset u
  fold u b c - b

def check (B : ℤ) : ℤ → Poly → List ℕ → Bool
  | _, [], [] => true
  | _, [], _::_ => false
  | d, a::as, [] => decide (|a*d| ≤ B) && check B (2*d) as []
  | d, a::as, j::js => decide (|a*d-B*((j:ℤ)-unit)| ≤ B) && check B (2*d) as js

def unpack : ℕ → ℤ → Poly
  | 0, _ => []
  | n+1, a => Density.last a :: unpack n (Density.high a)

def test (A : Poly) (c : List ℕ) :=
  check (96*Atlas.base A) unit (unpack 97 (Atlas.raw A 0)) c

end
end VortexM2.FastQ
