import VortexM2.EdgeComplete
import VortexM2.ArcBounds

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

open Wall

def baseTick (m : ℕ) : ℤ := if m = 5 then 10010 else 9855

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem poly_checks (m : ℕ) :
    scan (mul (-1) (config m).low) (-10000*tick) 20 2 = true ∧
    scan (config m).high (baseTick m*tick) 30 3 = true ∧
    scan (mul (-1) (config m).high) (-10100*tick) 18 3 = true ∧
    scan (config m).low (8000*tick) 10 4 = true := by
  unfold config baseTick
  split
  · decide +kernel
  split
  · decide +kernel
  split <;> decide +kernel

theorem fifth : scan (config 5).low (9720*tick) 16 2 = true := by decide +kernel

#print axioms poly_checks
#print axioms fifth

end
end VortexM2.ContactArc
