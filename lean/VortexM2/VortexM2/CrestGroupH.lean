import VortexM2.CrestCheck

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem groupH : Group 101 14 := by decide +kernel

end
end VortexM2.Crest
