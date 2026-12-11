import VortexM2.KernelBounds
import VortexM2.CornerChart

namespace VortexM2

theorem norm_sq_one_sub_polar (r s : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * polarUnit s‖^2 = 1 - 2*r*Real.cos s + r^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    zero_sub, polarUnit]
  linear_combination (r^2)*(Real.sin_sq_add_cos_sq s)

theorem kernelN_as_norm_square (s y : ℝ) :
    kernelN s y =
      Real.exp y/2 * ‖(1 : ℂ) - (Real.exp (-y) : ℂ) * polarUnit s‖^2 := by
  rw [norm_sq_one_sub_polar, kernelN, Real.cosh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos y).ne']
  ring

theorem poisson_ratio_formula (s y : ℝ) :
    Real.sinh y / kernelN s y =
      (1 - Real.exp (-y)^2) / ‖(1 : ℂ)-(Real.exp (-y) : ℂ)*polarUnit s‖^2 := by
  rw [kernelN_as_norm_square, Real.sinh_eq, Real.exp_neg]
  generalize ‖(1 : ℂ) - ((Real.exp y)⁻¹ : ℝ)*polarUnit s‖^2 = L
  by_cases h : L = 0
  · rw [h, mul_zero, div_zero, div_zero]
  · field_simp [(Real.exp_pos y).ne', h]
    ring

end VortexM2
#print axioms VortexM2.kernelN_as_norm_square
#print axioms VortexM2.poisson_ratio_formula
