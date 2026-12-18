import VortexM2.ShortFitInteger

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem guard2 : bank2.length = 112 ∧ coeff2.length = 23 ∧ Density.mass coeff2 ≤ 2*scale ∧
    ∀ j : Fin 112, Test coeff2 code2 j := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem guard3 : bank3.length = 112 ∧ coeff3.length = 23 ∧ Density.mass coeff3 ≤ 2*scale ∧
    ∀ j : Fin 112, Test coeff3 code3 j := by decide +kernel

end
end VortexM2.ShortFit
