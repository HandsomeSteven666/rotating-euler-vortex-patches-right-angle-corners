import VortexM2.FourthSelect

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem prefix_integral (d r : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    (∫ s in (0:ℝ)..r, kernelW d t s y) =
      4*r*min t y - 2*(corr 0 r (0-y) - corr d r (t-y)) := by
  have h (s : ℝ) : kernelW d t s y =
      2*(t+Five.logs 0 (0-y) s-Five.logs d (t-y) s) := by
    simp only [Five.logs,zero_sub,sub_zero,add_zero,kernelW,kernelDplus,kernelDminus,kernelN,
      Real.cosh_neg]
    ring
  have ha := (Five.logs_cont 0 (sub_ne_zero.mpr hy.ne)).intervalIntegrable (μ := volume) 0 r
  have hb := (Five.logs_cont d (sub_ne_zero.mpr hne)).intervalIntegrable (μ := volume) 0 r
  have hc := (continuous_const (y := t)).intervalIntegrable (μ := volume) 0 r
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hc.add ha) hb,
    intervalIntegral.integral_add hc ha,intervalIntegral.integral_const,
    Five.log_integral _ _ (sub_ne_zero.mpr hy.ne),
    Five.log_integral _ _ (sub_ne_zero.mpr hne),smul_eq_mul,
    abs_of_neg (sub_neg.mpr hy)]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,abs_of_neg (sub_neg.mpr h)]
    ring
  rw [min_eq_right h.le,abs_of_pos (sub_pos.mpr h)]
  ring

theorem row (r : ℝ) (hy : y ∈ Ioo 0 t) :
    (∫ s in r..Real.pi, top t (s,y)) =
      4*(Real.pi-r)*(weight 4 y*y) +
        2*((weight 4 y*corr 0 r (0-y)) - (weight 4 y*corr Real.pi r (t-y))) := by
  have hi := (kernelW_angle_continuous Real.pi t y hy.1 hy.2.ne').intervalIntegrable (μ := volume)
  have hh := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r Real.pi)
  rw [kernelW_angle_mean _ _ _ hy.1 hy.2.ne',prefix_integral _ r hy.1 hy.2.ne',min_eq_right hy.2.le] at hh
  simp only [top,W]
  rw [intervalIntegral.integral_const_mul]
  linear_combination weight 4 y * hh

end
end VortexM2.Fourth
