import VortexM2.CeilingPrefix

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem quad (hs : 0 < s) : s-s^2/6 ≤ centerA s := by
  unfold centerA
  have h : s/(2*Real.pi) ≤ s/6 := by
    apply div_le_div_of_nonneg_left hs.le (by norm_num)
    linarith [Real.pi_gt_three]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

theorem factor_arg (hs : s ∈ Ioc 0 Real.pi) : centerArg s ≤ centerZ s := by
  have h := centerArg_pos hs.1 hs.2
  have h' := (centerZ_range hs.1 hs.2).1
  rw [centerZ,if_neg hs.1.ne',inv_pos] at h'
  rw [centerZ,if_neg hs.1.ne',← one_div,le_div_iff₀ h']
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at he
  have hh := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at hh
  linarith only [hh]

theorem short (hs : s ∈ Ioc 0 (4/5)) : s ≤ old s := by
  have h : s ∈ Ioc 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  have ha : 85/100*s ≤ centerA s :=
    Wall.qfrac hs.1.le (by linarith [hs.2,Real.pi_gt_three])
  have hx : s/2 ≤ centerArg s := by
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [ha,mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hs.1.le,hs.1]
  have hz := centerZ_range h.1 h.2
  have hb := near_factor ⟨hz.1.le,hz.2⟩
  have hp : 0 ≤ centerA s := by linarith [hs.1]
  rw [Corner.value h]
  linarith only [quad hs.1,mul_le_mul_of_nonneg_left hb hp,
    mul_le_mul_of_nonneg_left (hx.trans (factor_arg h)) hp,
    mul_le_mul_of_nonneg_right ha hs.1.le,sq_nonneg s]

theorem tall (hs : s ∈ Ioc 0 Real.pi) (hl : 4/5 ≤ s) :
    18/10*centerA s ≤ old s := by
  have he := far_factor ⟨(Layer.z_base hs).1 hl,(centerZ_range hs.1 hs.2).2⟩
  rw [Corner.value hs,mul_comm (centerA s)]
  exact mul_le_mul_of_nonneg_right he
    ((half_pos hs.1).le.trans (Wall.qrange ⟨hs.1.le,hs.2⟩).1)

theorem minimum (hs : s ∈ Ioc 0 Real.pi) : min s (Real.pi/2) ≤ old s := by
  rcases le_or_gt s (4/5) with hl|hl
  · exact (min_le_left _ _).trans (short ⟨hs.1,hl⟩)
  have he := tall hs hl.le
  let u := min s (Real.pi/2)
  have hu : 0 ≤ u := le_min hs.1.le (half_pos Real.pi_pos).le
  have hl' : u ≤ s := min_le_left _ _
  have hb : 3/4*u ≤ centerA u := Wall.qfrac hu (by
    linarith only [show u ≤ Real.pi/2 from min_le_right _ _])
  change u ≤ old s
  linarith only [Wall.qmono ⟨hu,hl'.trans hs.2⟩ ⟨hs.1.le,hs.2⟩ hl',hb,he,hu]

end
end VortexM2.Ceiling
