import VortexM2.PoleCenter
import VortexM2.PoleRim

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def rim_posData : Wall.Poly := [927,5747,-12357,14062,-5237]

theorem rim_pos (hx : x ∈ Icc 0 1) :
    0 ≤ rimCost x := by
  have h : Wall.scan rim_posData 0 4 4 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val rim_posData x = 1000 * ((rimCost x) - (0)) := by
    norm_num [rim_posData,Wall.val,rimCost]
    ring
  linarith only [he,hh]

def cost (x : ℝ) := if x ≤ 1/2 then centerCost x else rimCost x

theorem point (hd : d ∈ CapArc) (hs : Regular d s) :
    density s * turn 0 d s + cost (coord s) ≤ density s * kernelW d (center d) s (center s) := by
  have hx := limits ⟨hs.1.1.le,hs.1.2⟩
  unfold cost
  split
  · rename_i h
    exact final_point hd hs (by constructor <;> norm_num) (near hs.1 (domain hd))
      (by unfold centerCost; positivity) (centerCost_ok ⟨hx.1,by linarith⟩)
  rename_i h
  exact final_point hd hs (by constructor <;> norm_num) (far hs.1 hd (le_of_not_ge h))
    (rim_pos hx) (rimCost_ok hx)

#print axioms point

end
end VortexM2.Pole
