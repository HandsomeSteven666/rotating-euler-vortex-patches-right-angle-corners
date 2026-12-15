import VortexM2.FastQData

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test2 : test Density.a2 c2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem test3 : test Density.a3 c3 = true := by decide +kernel

end
end VortexM2.FastQ
