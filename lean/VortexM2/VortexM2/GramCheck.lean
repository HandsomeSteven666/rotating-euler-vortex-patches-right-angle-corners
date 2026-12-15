import VortexM2.GramPolynomial

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

set_option maxHeartbeats 1600000 in
theorem checked : ∀ i : Fin 12, area (gram i) ≤ 140 := by decide +kernel

#print axioms checked

end
end VortexM2.Gram
