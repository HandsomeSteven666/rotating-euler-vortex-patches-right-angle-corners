import VortexM2.LimitCenter

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

structure RaySource (s y : ℝ) : Prop where
  angle : s ∈ Ioc 0 Real.pi
  lo : 0 ≤ y
  cap : y ≤ 5*s

theorem RaySource.lower (h : RaySource s y) : 1/5*s^2 ≤ kernelN s y := by
  refine le_trans ?_ (kernelN_angular_minorant (s:=s) (y:=y)
    (by rw [abs_of_pos h.angle.1];exact h.angle.2))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]

theorem RaySource.npos (h : RaySource s y) : 0 < kernelN s y :=
  (mul_pos (by norm_num) (sq_pos_of_pos h.angle.1)).trans_le h.lower

theorem pole_short (h : RaySource s y) (hs : s ≤ 1/100) :
    ‖pole s y‖ ≤ 3/2/s := by
  have hp := h.angle.1
  have hn := h.npos
  have ha : 95/100 ≤ Real.exp (-y) := by
    linarith only [Real.add_one_le_exp (-y),hs,h.cap]
  have hf : 49/100*s^2 ≤ kernelN s y := by
    rw [kernelN]
    linarith only [Real.one_le_cosh y,Tip.cos_small ⟨hp,hs⟩,sq_nonneg s]
  have hv := mul_le_mul ha hf (by positivity) (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [pole,norm_inv,inv_pow,step_sq,← one_div,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hv,sq_nonneg s]

theorem pole_long (h : RaySource s y) : ‖pole s y‖ ≤ 5/s := by
  have hp := h.angle.1
  have hn := h.npos
  have hx : pole s y - 1 = expPolar y s / step s y := by
    rw [pole,inv_eq_one_div,eq_div_iff (step_ne hn),sub_mul,div_mul_cancel₀ _ (step_ne hn)]
    rw [step]
    ring
  have hh : ‖pole s y - 1‖ ≤ (5/3)/s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hx,norm_div,norm_expPolar,div_pow,step_sq,div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hy := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.lo)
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


theorem angle_le (h : Target d t) (g : RaySource s y) (hx : 4*d ≤ s) :
    ‖step d t‖ * ‖pole s y‖ ≤ 3/5 := by
  have hp := g.angle.1
  have hd := h.arg.1
  rcases le_total s (1/100) with hl|hl
  · refine (mul_le_mul (step_bound h).1 (pole_short g hl) (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hx,hd]
  refine (mul_le_mul (step_bound h).1 (pole_long g) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [h.arg.2,hl]

theorem flux_ray (h : RaySource s y) : s*kernelU s y ≤ 10 := by
  rw [← pole_re h.npos]
  have he := mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (pole_long h)) h.angle.1.le
  rw [mul_div_cancel₀ _ h.angle.1.ne'] at he
  linarith only [he]

end
end VortexM2.Limit
