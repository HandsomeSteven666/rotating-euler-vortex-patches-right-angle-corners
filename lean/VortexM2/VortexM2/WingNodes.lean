import VortexM2.WingCounts
import VortexM2.WingMain

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

open PanelTrace RootGrid
open VortexM2.Lens (schedule)

def angle (m i j : ℕ) : ℝ :=
  Limit.angle (locate (schedule.edge i) (schedule.width i)
    (node (VortexM2.Lens.count m i) j))

theorem replace_nodes (hm : 2 ≤ m) (hi : 302 ≤ i) (F : ℝ → ℝ) (j : ℕ) :
    fast m F (angle m i j) = replacement m (order (angle m i j)) F (angle m i j) := by
  have ha := (locate_range (a:=schedule.edge i) (schedule.step i)
    (node_mem (VortexM2.Lens.count m i) j)).1
  rw [angle,fast_eq hm,density,if_pos (no_secondary_logs hi ha)]

theorem principal_nodes (hi : 882 ≤ i) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) :
    fast m F (angle m i j) = principal m F (angle m i j) := by
  have ha := (locate_range (a:=schedule.edge i) (schedule.step i)
    (node_mem (VortexM2.Lens.count m i) j)).1
  rw [angle,fast,if_pos (no_secondary_terms hi ha)]

end
end VortexM2.Wing
