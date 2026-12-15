import VortexM2.PivotParts

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def gap (m : ℕ) (d t : ℝ) :=
  decay t*cusp d - if m = 3 then slope d (t/3)^2 * (decay (t/3)+1/2) else 0

theorem cube (t : ℝ) : decay t = decay (t/3)^3 := by
  unfold decay
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem square (t : ℝ) : weight 3 t = decay (t/3)^2 := by
  unfold weight decay
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem gap_eq (hm : m = 2 ∨ m = 3) (hd : 0 < d) (t : ℝ) :
    d * re d t = height m t + d^2*gap m d t := by
  rw [re_eq hd]
  rcases hm with rfl|rfl
  · have h : weight 2 t = decay t := by norm_num [weight,decay]
    rw [height,h,gap,if_neg (by decide),sub_zero,cusp]
    push_cast
    field_simp
    ring
  rw [height,square,gap,if_pos rfl,slope,cusp,cube t]
  push_cast
  field_simp
  ring

end
end VortexM2.Pivot
