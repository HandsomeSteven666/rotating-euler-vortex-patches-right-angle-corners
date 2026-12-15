import VortexM2.FastQEdges
import VortexM2.PlaneFitTrace

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}
open Fine (scale scale_pos)
variable {H : Poly} {j : ℕ} {α β : ℤ} {e : List ℕ}

def packed (e : List ℕ) (j : ℕ) := e.getD (j / 16) 0 >>> (352 * (j % 16))
def midpoint (e : List ℕ) (j : ℕ) := packed e j % 2^240
def edge (e : List ℕ) (j : ℕ) : ℤ := (((packed e j >>> 240) % 2^112:ℕ):ℤ) - 2^111

def fac : ℕ := Nat.factorial 32

def accumulate (x : ℤ) : Poly → ℕ → ℤ
  | [], _ => 0
  | a::p, n => a * ((fac / (n+1) : ℕ):ℤ) * x^(n+1) * (scale:ℤ)^(32-(n+1))
     + accumulate x p (n+1)

def size : ℤ := fac * (scale:ℤ)^32 * 88 * Density.unit
def ten : ℤ := 10^16

def acc (H : Poly) (j : ℕ) :=
  accumulate (88 * (LogFit.shiftCode (Fine.zi j) PlaneFit.logTop : ℤ) - scale) H 0

def num (H : Poly) (a b : ℤ) (e : List ℕ) (j : ℕ) : ℤ :=
  a * (unit:ℤ)^2 * Fine.zi j * size +
    ((unit:ℤ)^2 - (midpoint e j:ℤ)^2) *
    (scale * ten * size + b * Fine.zi j * size + acc H j * ten * Fine.zi j)

def denom (j : ℕ) : ℤ := ten * (unit:ℤ)^2 * Fine.zi j * size

def passes (c : List ℕ) (H : Poly) (a b : ℤ) (e : List ℕ) (j : ℕ) :=
  decide (midpoint e j = run c (Fine.zi j)) &&
    decide (|num H a b e j * 2^96 - edge e j * denom j| ≤ denom j)

def a2 : ℤ := 42740732115573247
def b2 : ℤ := -468984374689705114
def a3 : ℤ := 24975437834720752
def b3 : ℤ := -444863581529766805

end
end VortexM2.FastQ
