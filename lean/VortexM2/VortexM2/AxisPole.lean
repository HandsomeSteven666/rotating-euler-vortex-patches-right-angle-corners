import VortexM2.MfoldEndpoint
import VortexM2.StreamKernelIdentity

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def step (d t : ℝ) := 1 - expPolar t d
def pole (s y : ℝ) := (step s y)⁻¹

theorem step_sq (s y : ℝ) : ‖step s y‖^2 = 2 * Real.exp (-y) * kernelN s y := by
  rw [kernelN_as_norm_square,step,expPolar,Real.exp_neg]
  field_simp
  ring

theorem step_ne (hn : 0 < kernelN s y) : step s y ≠ 0 := by
  have ht : 0 < ‖step s y‖^2 := (step_sq s y).symm ▸
    mul_pos (mul_pos two_pos (Real.exp_pos _)) hn
  exact fun h => by rw [h,norm_zero] at ht; norm_num at ht

theorem pole_re (hn : 0 < kernelN s y) : 2 * (pole s y).re = kernelU s y := by
  have hp : 0 < ‖step s y‖^2 := by rw [step_sq]; positivity
  rw [pole,Complex.inv_re,Complex.normSq_eq_norm_sq,kernelU,poisson_ratio_formula]
  change 2*((step s y).re / ‖step s y‖^2) =
    1+(1-Real.exp (-y)^2)/‖step s y‖^2
  field_simp
  rw [step,expPolar,norm_sq_one_sub_polar]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,polarUnit,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem pole_quad (hn : 0 < kernelN s y) :
    ‖pole s y ^ 2 - pole s y‖ = 1/(2*kernelN s y) := by
  have he : pole s y ^ 2 - pole s y = expPolar y s / (step s y)^2 := by
    rw [pole,inv_eq_one_div]
    have ht := step_ne hn
    field_simp
    unfold step
    ring
  rw [he,norm_div,norm_pow,norm_expPolar,step_sq]
  field_simp
  ring

end
end VortexM2.Axis
