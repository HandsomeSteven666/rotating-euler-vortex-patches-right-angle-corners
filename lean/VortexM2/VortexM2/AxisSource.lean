import VortexM2.AxisShift
import VortexM2.AxisFlux

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

structure Source (m : ℕ) (s y : ℝ) : Prop where
  angle : s ∈ Ioc 0 Real.pi
  span : y ∈ Icc (46/100*s) (2*s)
  short : s ≤ 1/100 → 99/100*s ≤ y
  speed : 3/10*s ≤ 2/(m:ℝ)*y

theorem Source.pos (h : Source m s y) : 0 ≤ y := by linarith only [h.angle.1,h.span.1]

theorem Source.lower (h : Source m s y) : 3/10*s^2 ≤ kernelN s y := by
  have he := kernelN_angular_minorant (s:=s) (y:=0)
    (by rw [abs_of_pos h.angle.1];exact h.angle.2)
  have hh : 1/5 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  rw [kernelN,Real.cosh_zero] at he
  have hp := h.angle.1
  rw [kernelN]
  linarith only [Wedge.cosh_low y,pow_le_pow_left₀ (by positivity) h.span.1 2,
    (mul_le_mul_of_nonneg_right hh (sq_nonneg s)).trans he,sq_nonneg s]

theorem Source.npos (h : Source m s y) : 0 < kernelN s y :=
  lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos h.angle.1)) h.lower

theorem Source.tight (h : Source m s y) (hs : s ≤ 1/100) :
    95/100*s^2 ≤ kernelN s y := by
  have hp := h.angle.1
  rw [kernelN]
  linarith only [Wedge.cosh_low y,pow_le_pow_left₀ (by positivity) (h.short hs) 2,
    Tip.cos_small ⟨hp,hs⟩,sq_nonneg s]

theorem Source.pole_short (h : Source m s y) (hs : s ≤ 1/100) :
    ‖pole s y‖ ≤ 3/4/s := by
  have hp := h.angle.1
  have hn := h.npos
  have ha : 98/100 ≤ Real.exp (-y) := by
    linarith only [Real.add_one_le_exp (-y),hs,h.span.2]
  have hv := mul_le_mul ha (h.tight hs) (by positivity) (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [pole,norm_inv,inv_pow,step_sq,← one_div,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hv,sq_nonneg s]

theorem Source.pole_long (h : Source m s y) : ‖pole s y‖ ≤ 5/s := by
  have hp := h.angle.1
  have hn := h.npos
  have hx : pole s y - 1 = expPolar y s / step s y := by
    rw [pole,inv_eq_one_div,eq_div_iff (step_ne hn),sub_mul,div_mul_cancel₀ _ (step_ne hn)]
    rw [step]
    ring
  have hh : ‖pole s y - 1‖ ≤ (3/2)/s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hx,norm_div,norm_expPolar,div_pow,step_sq,div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hy := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.pos)
    have hv := mul_le_mul_of_nonneg_right hy (sq_nonneg s)
    rw [pow_two (Real.exp _),mul_assoc]
    apply le_trans (b:=Real.exp (-y) * (s^2)) (mul_le_mul_of_nonneg_left
      (hv.trans_eq (one_mul _)) (Real.exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left h.lower (Real.exp_pos (-y)).le,
      mul_nonneg (Real.exp_pos (-y)).le (sq_nonneg s)]
  have he := norm_add_le (pole s y - 1) 1
  rw [sub_add_cancel,norm_one] at he
  refine he.trans ((add_le_add hh le_rfl).trans ?_)
  rw [div_add_one hp.ne',div_le_div_iff_of_pos_right hp]
  linarith only [h.angle.2,Real.pi_lt_d2]

end
end VortexM2.Axis
