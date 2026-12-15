import VortexM2.ContactArcCut

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem mid_price (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/5)) :
    84/100*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y := by
  let r := cutHeight G y
  have hl : 7/10*y ≤ r := (wide_cut hg hy).1
  have hu : r ≤ 7/5*y := middle_cut hg hy
  have hp := hy.1
  have he := hy.2
  have hr : 0 ≤ r := by linarith
  have hs : 986/1000*r ≤ Real.sin r := by
    have h : r ≤ 28/100 := by linarith
    linarith only [sin_cubic_lower hr,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr h 2) hr,hr]
  have hN : kernelN r y ≤ 1/2*r^2+51/100*y^2 := by
    unfold kernelN
    linarith only [Tip.cosh_sq hp.le,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le he 2)
      (sub_nonneg.mpr (Real.one_le_cosh y)),one_sub_cos_le_quad r,sq_nonneg y]
  have hc : 914/1000 ≤ y*curvature (cutHeight G y) y := by
    rw [curvature,← mul_div_assoc,le_div_iff₀ (kernelN_angle_pos hp.ne' _)]
    change 914/1000*kernelN r y ≤ y*Real.sin r
    linarith only [hN,mul_le_mul_of_nonneg_left hs hp.le,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_right hu hp.le,
      sq_nonneg y]
  have hw : 92/100 ≤ weight m y := by
    unfold weight
    linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*y),he,
      mul_le_mul_of_nonneg_right (Tip.rate hm) hp.le]
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [mul_le_mul hw hc (by norm_num) (wpos m y).le]

theorem half_price (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/2)) :
    52/100*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y := by
  let r := cutHeight G y
  have hl : 7/10*y ≤ r := (half_cut hg hy).1
  have hu : r ≤ 2*y := (half_cut hg hy).2
  have hp := hy.1
  have he := hy.2
  have hr : 0 ≤ r := by linarith
  have hs : 83/100*r ≤ Real.sin r := by
    have h : r ≤ 1 := by linarith
    linarith only [sin_cubic_lower hr,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr h 2) hr,hr]
  have hN : kernelN r y ≤ 1/2*r^2+55/100*y^2 := by
    unfold kernelN
    linarith only [Tip.cosh_medium (z := y) ⟨hp.le,by linarith⟩,one_sub_cos_le_quad r]
  have hc : 65/100 ≤ y*curvature (cutHeight G y) y := by
    rw [curvature,← mul_div_assoc,le_div_iff₀ (kernelN_angle_pos hp.ne' _)]
    change 65/100*kernelN r y ≤ y*Real.sin r
    linarith only [hN,mul_le_mul_of_nonneg_left hs hp.le,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hu hp.le,
      sq_nonneg y]
  have hw : 8/10 ≤ weight m y := by
    unfold weight
    linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*y),he,
      mul_le_mul_of_nonneg_right (Tip.rate hm) hp.le]
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [mul_le_mul hw hc (by norm_num) (wpos m y).le]

theorem half_log : 9/10 ≤ Real.log ((1/2)/(1/5)) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  have h := Real.exp_bound' (x := (9/10:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

end
end VortexM2.ContactArc
