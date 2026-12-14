import VortexM2.FlowSum
import VortexM2.FlowData5
import VortexM2.FlowData6
import VortexM2.FlowData7
import VortexM2.FlowData8

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

theorem upper_wall (hm : 5 ≤ m) (hu : m ≤ 8) : flux m (Cell.top m) ≤ 2/3 := by
  interval_cases m
  · exact budget (by decide) sum5_ok proof5
  · exact budget (by decide) sum6_ok proof6
  · exact budget (by decide) sum7_ok proof7
  · exact budget (by decide) sum8_ok proof8

theorem all_profiles {G : ℝ → ℝ} (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) :
    0 < flux m G ∧ flux m G ≤ 2/3 := by
  have hf := (flux_bounds (by omega : 1 ≤ m) hg.2.measurable
    (fun _ hx hy => (interior_height (Cell.walls m) hg ⟨hx,hy⟩).1)
    (M := 8/5) (fun x hx => ((Cell.walls m).cap hg x hx).2.1)).1
  exact ⟨hf,(Cell.flux_top hg).trans (upper_wall hm hu)⟩

theorem speed_bound {G : ℝ → ℝ} (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) :
    1/2 - 2/(3*(m:ℝ)) ≤ speed m G := by
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [speed,sub_le_sub_iff_left,← div_div]
  exact div_le_div_of_nonneg_right (all_profiles hm hu hg).2 hp.le

#print axioms upper_wall
#print axioms all_profiles
#print axioms speed_bound

end
end VortexM2.Flow
