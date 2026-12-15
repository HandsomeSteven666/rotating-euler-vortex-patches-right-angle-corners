import VortexM2.AngleFold

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def mass (y s : ℝ) := 2*s + 2*Real.arctan (Real.sin s/(Real.exp y-Real.cos s))

theorem cancel (y : ℝ) : Real.exp y * Real.exp (-y) = 1 := by
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem mass_id (s y : ℝ) :
    (Real.exp y-Real.cos s)^2 + Real.sin s^2 = 2*Real.exp y*kernelN s y := by
  rw [kernelN,Real.cosh_eq]
  linarith only [Real.sin_sq_add_cos_sq s,cancel y]

theorem mass_deriv (s : ℝ) (hy : 0 < y) : HasDerivAt (mass y) (kernelU s y) s := by
  have hp := kernelN_angle_pos hy.ne' s
  have h : 0 < Real.exp y-Real.cos s := sub_pos.mpr ((Real.cos_le_one s).trans_lt
    (Real.one_lt_exp_iff.mpr hy))
  have hq := (Real.hasDerivAt_sin s).div
    ((Real.hasDerivAt_cos s).const_sub (Real.exp y)) h.ne'
  have hb := (Real.hasDerivAt_arctan _).comp s hq
  unfold mass
  convert (((hasDerivAt_id' s).const_mul 2).add (hb.const_mul 2)) using 1
  have hh : 1 + (Real.sin s / (Real.exp y - Real.cos s))^2 =
      2*Real.exp y*kernelN s y/(Real.exp y-Real.cos s)^2 := by
    rw [← mass_id,div_pow,add_div,div_self (pow_ne_zero _ h.ne')]
  have e (a b c : ℝ) (hc : c ≠ 0) : 1/(a/c)*(b/c) = b/a := by
    rw [one_div,inv_div,div_mul_div_comm,mul_comm c b,mul_div_mul_right _ _ hc]
  rw [hh,kernelU,e _ _ _ (pow_ne_zero _ h.ne')]
  field_simp
  rw [← mul_assoc _ (2*Real.exp y) (kernelN s y)]
  apply congrArg (fun a => a * kernelN s y)
  rw [kernelN,Real.sinh_eq,Real.cosh_eq]
  linarith only [Real.sin_sq_add_cos_sq s,cancel y]

theorem mass_total (r : ℝ) (hy : 0 < y) :
    (∫ s in r..Real.pi, kernelU s y) = 2*Real.pi - mass y r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => mass_deriv s hy)
    ((kernelU_angle_continuous hy).intervalIntegrable _ _)]
  simp [mass]

end
end VortexM2.Angle
