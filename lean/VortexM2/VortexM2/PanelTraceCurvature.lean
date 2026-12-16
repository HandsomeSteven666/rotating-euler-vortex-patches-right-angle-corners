import VortexM2.AtlasEncode

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Density (pack mass half radix last high)
open Atlas (base vector)
open Wall (Poly)

variable {i : ℕ}

def dial (i : ℕ) := if i = 0 ∨ i = 16 then (12:ℕ) else 17
def roundUp (i y : ℕ) := (dial i*y+8)/9

/-- Horner bounds for the polynomial, its derivative and the variation of the derivative. -/
def scan (i : ℕ) : ℕ → ℤ → ℕ × ℕ × ℕ
  | 0, v => if v = 0 then (0,0,0) else (radix.toNat,0,0)
  | n+1, v =>
    let b := scan i n (high v)
    ((last v).natAbs + roundUp i b.1, b.1 + roundUp i b.2.1, 2*b.2.1 + roundUp i b.2.2)

def curve (A : Poly) (i : ℕ) : Bool :=
  let b := scan i 97 (Atlas.raw A i)
  decide ((b.1:ℤ) < half) && decide ((b.2.1:ℤ) ≤ 3*Atlas.radius i*base A) &&
    decide (96*(b.2.2:ℤ) ≤ 56*Atlas.radius i^2*base A)

def bends (A : Poly) := (List.range 17).all (curve A)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem bends_two : bends Density.a2 = true := by decide +kernel
theorem bends_three : bends Density.a3 = true := by decide +kernel

end
end VortexM2.PanelTrace
