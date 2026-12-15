import VortexM2.LogFitTable

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

set_option maxRecDepth 10000 in
theorem logTwo_eq : logTwo = two := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem correct (r : Fin 96) : ∀ i : Fin 32, read r i = slow r i := by
  fin_cases r <;> decide +kernel

end
end VortexM2.LogFit
