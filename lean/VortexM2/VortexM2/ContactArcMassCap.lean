import VortexM2.ContactArcCut

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def parabola (y s : ℝ) := (385/100*y^2-266/100*s^2)/y^3

theorem parabola_le (hy : y ∈ Ioc 0 endY) (hs : x ∈ Icc 0 (82/100*y)) :
    parabola y x ≤ Vertical.pair 0 y x := by
  have he : y ≤ 37/5000 := hy.2
  have hp := hy.1
  have hh : kernelN x y ≤ 501/1000*y^2+x^2/2 := by
    unfold kernelN
    linarith only [Tip.cosh_small ⟨hp.le,by linarith only [he]⟩,one_sub_cos_le_quad x]
  have hl : 0 ≤ 385/100*y^2-266/100*x^2 := by
    linarith only [pow_le_pow_left₀ hs.1 hs.2 2,sq_nonneg y]
  rw [parabola,Vertical.pair,sub_zero,add_zero,← two_mul,Reflected.mass,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (kernelN_angle_pos hp.ne' _)]
  linarith only [mul_le_mul_of_nonneg_left hh hl,sq_nonneg (x^2-225/1000*y^2),
    sq_nonneg (x*y),sq_nonneg (y^2),mul_le_mul_of_nonneg_right (sh hp) (pow_nonneg hp.le 3)]

theorem parabola_integral (hy : 0 < y) :
    266/100 ≤ ∫ s in (0:ℝ)..(82/100*y), parabola y s := by
  have hi : IntervalIntegrable (fun _ => 385/100*y^2) volume 0 (82/100*y) :=
    continuous_const.intervalIntegrable _ _
  have hj := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 (82/100*y)).const_mul (266/100:ℝ)
  unfold parabola
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_pow,le_div_iff₀ (by positivity)]
  norm_num
  linarith only [pow_pos hy 3]

theorem mass_ceiling (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    J (cutHeight G y) 0 y ≤ 364/100 := by
  have hp := hy.1
  have h (a b : ℝ) := (pc 0 hp.ne').intervalIntegrable (μ := volume) a b
  have hc : Continuous (parabola y) := by unfold parabola; fun_prop
  have ha := (parabola_integral hp).trans (intervalIntegral.integral_mono_on
    (show 0 ≤ 82/100*y by positivity) (hc.intervalIntegrable _ _) (h _ _)
    (fun _ hs => parabola_le hy hs))
  have hb := intervalIntegral.integral_nonneg (μ := volume) (start_cut hg hy) (fun s _ => pair_nn 0 s hp)
  have hh := Vertical.full 0 hp
  unfold J at *
  linarith only [ha,hb,hh,Real.pi_lt_d2,intervalIntegral.integral_add_adjacent_intervals
    (h 0 (82/100*y)) (h _ (cutHeight G y)),intervalIntegral.integral_add_adjacent_intervals
    (h 0 (cutHeight G y)) (h _ Real.pi)]

end
end VortexM2.ContactArc
