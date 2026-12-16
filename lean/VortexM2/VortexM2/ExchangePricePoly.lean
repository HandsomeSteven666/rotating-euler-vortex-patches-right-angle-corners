import VortexM2.GramPolynomial
import VortexM2.ExactLeaves

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open QPoly

def ratioPoly (i : Dozen.Id) :=
  scale (1/64) (QPoly.mul (QPoly.mul [1,-15/16] [1,-15/16]) (Gram.base i))

def scaledPoly (i : Dozen.Id) :=
  scale (1/256) (QPoly.mul (QPoly.mul [0,15/16] [1,-15/16]) (Gram.base i))

def differentiate : QPoly.P → QPoly.P
  | [] => []
  | _::q => QPoly.add q (0::differentiate q)

def checkPoly (q : QPoly.P) (b : ℚ) := leafChecks q (q.length-1) b

def halfChecks (q : QPoly.P) (b : ℚ) :=
  checkPoly (linearComp 0 (1/2) q) b && checkPoly (linearComp (1/2) (1/2) q) b

def priceCheck (i : Dozen.Id) :=
  checkPoly (ratioPoly i) 12615 &&
    halfChecks (scaledPoly i) 165 && halfChecks (differentiate (scaledPoly i)) 3000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem price0 : priceCheck 0 = true := by decide +kernel

end
end VortexM2.Exchange
