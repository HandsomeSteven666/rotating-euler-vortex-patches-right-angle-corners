import VortexM2.LimitCenter

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem im_low (h : Target d t) : d - 2*d^2 ≤ -(step d t).im := by
  have hp := h.arg.1
  have hs := mul_le_mul_of_nonneg_left (sin_cubic_lower hp.le) (Real.exp_pos (-t)).le
  have hu := mul_le_mul_of_nonneg_right (exp_range h).2 (pow_pos hp 3).le
  simp only [step,expPolar,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,polarUnit,zero_mul,add_zero,zero_sub,neg_neg]
  linarith only [hs,hu,mul_le_mul_of_nonneg_right h.ht.2 hp.le,sq_nonneg d,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) hp.le,
    mul_le_mul_of_nonneg_right h.arg.2 (sq_nonneg d)]

theorem re_gap (h : Target d t) : |(step d t).re - t| ≤ d^2 := by
  rw [comp_re,abs_le]
  constructor
  · linarith only [(turn h).1,height_minus_correction_le_quad h.pos,
      pow_le_pow_left₀ h.pos h.ht.2 2,sq_nonneg d]
  linarith only [(turn h).2,correctionH_le_height t,sq_nonneg d]

theorem square_step (h : CloseToRay d t) :
    |(step d t ^ 2).re| ≤ 60/endpointWeight d*d^2 := by
  have hp := h.phase.1
  have hh := h.target
  have ha : |(step d t).re + (step d t).im| * endpointWeight d ≤ 20*d := by
    have hi : |d + (step d t).im| ≤ 2*d^2 := by
      rw [abs_le]
      constructor <;> linarith only [im_low hh,(imag_range hh).2,sq_nonneg d]
    have hr : |(step d t).re + (step d t).im| ≤ d^2 + |t-d| + 2*d^2 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
        (abs_le.mp (re_gap hh)).1,(abs_le.mp (re_gap hh)).2,neg_abs_le (t-d),le_abs_self (t-d)]
    linarith only [mul_le_mul_of_nonneg_right hr h.pos.le,h.error,hp,
      mul_le_mul_of_nonneg_left (h.prod.trans Real.pi_lt_four.le) hp.le]
  have hb : |(step d t).re - (step d t).im| ≤ 3*d := by
    rw [abs_le]
    constructor <;> linarith only [(real_range hh).1,(real_range hh).2,
      (imag_range hh).1,(imag_range hh).2,hp]
  rw [pow_two,Complex.mul_re,← sq,← sq,sq_sub_sq,abs_mul,div_mul_eq_mul_div,le_div_iff₀ h.pos]
  linarith only [mul_le_mul ha hb (abs_nonneg _) (by positivity)]

end
end VortexM2.Limit
