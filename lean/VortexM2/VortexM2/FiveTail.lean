import VortexM2.FivePoint

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Probe (tax wp tax_cont tax_int)

theorem cover_pos (hy : y ≤ edge) : 0 ≤ cover y := by
  unfold cover
  unfold edge at hy
  linarith

theorem cover_sq (hy : y ∈ Icc 0 edge) :
    offset y+1-y+(offset y)^2/2 ≤ cover y := by
  have h := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  unfold edge at h
  unfold cover offset
  linarith only [h,hy.1]

theorem tail_lower (c : ℝ) (hy : 0 < y) (ha : y*width ≤ a) (hb : a ≤ width) :
    -(2*width*c^2) ≤ ∫ s in a..width, tax c y s := by
  have i : IntervalIntegrable (fun _ => c+1) volume a width :=
    continuous_const.intervalIntegrable _ _
  have j : IntervalIntegrable (fun s => s) volume a width :=
    continuous_id'.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hb ((i.sub (j.div_const width)).const_mul (4:ℝ))
    ((tax_cont c hy).intervalIntegrable _ _) (by
      intro s hs
      have he := (le_div_iff₀ wp).mpr (ha.trans hs.1)
      rw [tax,max_eq_right he]
      linarith only [Real.log_le_sub_one_of_pos (hy.trans_le he)])
  apply le_trans _ h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i (j.div_const width),
    intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id,smul_eq_mul]
  have hw := wp
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (width*c+width-a)]

theorem upper_tax (hy : y ∈ Ioc 0 edge) (ha : y*width ≤ a) (hb : a ≤ width) :
    (∫ s in (0:ℝ)..a, tax (offset y) y s) ≤ 4*width*cover y := by
  have i := (tax_cont (offset y) hy.1).intervalIntegrable (μ := volume)
  have h := tax_int (offset y) ⟨hy.1,hy.2.trans (by norm_num [edge])⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ a) (i _ _)] at h
  linarith only [h,tail_lower (offset y) hy.1 ha hb,
    mul_le_mul_of_nonneg_left (cover_sq ⟨hy.1.le,hy.2⟩) wp.le]

end
end VortexM2.Five
