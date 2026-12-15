import VortexM2.PolarR2N61

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkR2N61B25 (r : Fin 21) :
    matchesAt FastQ.c2 FastQ.edges2 61 dataR2N61 (25+r.val) := by
  fin_cases r <;> decide +kernel

end
end VortexM2.Polar
