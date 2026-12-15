import VortexM2.ContactArcSlope

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem bend (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : 0 < y)
    (hh : y < t) (ht : t ≤ endY) :
    94/100/t*((t-y)-y)^2 ≤ weight m y*(F (cutHeight G y) 0 (t-y) -
      F (cutHeight G y) 0 y - ((t-y)-y)*J (cutHeight G y) 0 y) := by
  have h := hy.trans hh
  have hv := sub_pos.mpr hh
  have hr := (layer_cut m hg.2 t y).1
  have he : y ∈ Ioc 0 endY := ⟨hy,hh.le.trans ht⟩
  rcases le_or_gt y (t-y) with hl|hl
  · let f (z : ℝ) := 94/100/t*(z-y)^2 + weight m y*J (cutHeight G y) 0 y*z
    have hb := growth (f := f) (g := fun z => weight m y*F (cutHeight G y) 0 z) hl (by
      intro z hz
      have hz' := hy.trans_le hz.1
      have hzt : z ≤ t := by linarith [hz.2]
      refine ⟨_,_,(((((hasDerivAt_id' z).sub_const y).pow 2).const_mul (94/100/t)).add
        ((hasDerivAt_id' z).const_mul _)),(dF 0 hr hz').const_mul _,?_⟩
      have hl' := (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2*(94/100)) (sub_nonneg.mpr hz.1)) hz' hzt).trans
        (slope hm hg he ⟨hz.1,hzt.trans ht⟩)
      norm_num
      rw [div_eq_mul_inv _ t] at hl' ⊢
      linarith only [hl'])
    unfold f at hb
    linarith only [hb]
  have hm' := debit_min hr (sub_pos.mpr hl) (sub_lt_self y hv)
  rw [loss,show y-(t-y)-y = -(t-y) by ring,abs_neg,abs_of_pos hv] at hm'
  have hu : 94/100/t ≤ weight m y*curvature (cutHeight G y) y := by
    have hf := price hm hg he
    rw [← div_eq_mul_inv] at hf
    exact (div_le_div_of_nonneg_left (by norm_num) hy hh.le).trans hf
  linarith only [mul_le_mul_of_nonneg_left hm' (wpos m y).le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ((t-y)-y))]

def firstCost (m : ℕ) (t y : ℝ) :=
  2*minMass m*(t-y) + 94/100/t*(t-2*y)^2

theorem first_cost (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : 0 < y)
    (hh : y < t) (ht : t ≤ endY) :
    firstCost m t y ≤ weight m y*loss (cutHeight G y) t y := by
  have hf := mass_floor hm hg (y := y) ⟨hy,hh.le.trans ht⟩
  rw [firstCost,loss,abs_of_pos (sub_pos.mpr hh)]
  linarith only [bend hm hg hy hh ht,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hh.le)]

end
end VortexM2.ContactArc
