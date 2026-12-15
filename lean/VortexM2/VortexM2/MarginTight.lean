import VortexM2.GramCheck

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

set_option maxHeartbeats 2000000 in
theorem checked : ∀ i : Fin 12, Gram.area (Gram.gram i) ≤ 130 := by decide +kernel

#print axioms checked

end
end VortexM2.Margin
