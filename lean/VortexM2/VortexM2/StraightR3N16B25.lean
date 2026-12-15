import VortexM2.StraightVerifier
import VortexM2.StraightR3N16

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkR3N16B25 (r : Fin 21) :
    passes poly3 FastQ.edges3 16 Polar.dataR3N16 (25+r.val) := by
  fin_cases r <;> decide +kernel

end
end VortexM2.Straight
