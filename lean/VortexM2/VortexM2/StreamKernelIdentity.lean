import VortexM2.PoissonMean

namespace VortexM2
noncomputable def expPolar (t d : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * polarUnit d

theorem expPolar_sub_factor (t d y s : ℝ) :
    expPolar t d - expPolar y s =
      expPolar t d * ((1 : ℂ) - (Real.exp (t-y) : ℂ) * polarUnit (s-d)) := by
  have hunit : polarUnit d * polarUnit (s-d) = polarUnit s := by
    rw [← polarUnit_add, show d + (s-d)=s by ring]
  have he : ((Real.exp (-t) : ℝ) : ℂ) * (Real.exp (t-y) : ℂ) = (Real.exp (-y) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  unfold expPolar
  rw [mul_sub, mul_one]
  congr 1
  calc
    (Real.exp (-y) : ℂ) * polarUnit s =
      (((Real.exp (-t) : ℝ) : ℂ) * (Real.exp (t-y) : ℂ)) *
        (polarUnit d * polarUnit (s-d)) := by rw [he, hunit]
    _ = ((Real.exp (-t) : ℂ) * polarUnit d) *
        ((Real.exp (t-y) : ℂ) * polarUnit (s-d)) := by ring

theorem norm_expPolar (t d : ℝ) : ‖expPolar t d‖ = Real.exp (-t) := by
  rw [expPolar, norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem norm_sq_expPolar_sub (t d y s : ℝ) :
    ‖expPolar t d - expPolar y s‖^2 =
      2 * Real.exp (-(t+y)) * kernelN (s-d) (t-y) := by
  rw [expPolar_sub_factor, norm_mul, norm_expPolar, mul_pow]
  have he := kernelN_as_norm_square (s-d) (y-t)
  rw [show -(y-t)=t-y by ring] at he
  rw [show kernelN (s-d) (y-t)=kernelN (s-d) (t-y) by
    unfold kernelN
    rw [show y-t = -(t-y) by ring, Real.cosh_neg]] at he
  have hre : Real.exp (-t)^2 = Real.exp (-(t+y)) * Real.exp (y-t) := by
    rw [show Real.exp (-t)^2 = Real.exp (-t)*Real.exp (-t) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hre, he]
  ring

theorem log_norm_expPolar_sub (t d y s : ℝ) (h : 0 < kernelN (s-d) (t-y)) :
    Real.log ‖expPolar t d - expPolar y s‖ =
      (Real.log 2 - (t+y) + Real.log (kernelN (s-d) (t-y))) / 2 := by
  have ht : (0 : ℝ) < 2 * Real.exp (-(t+y)) := by positivity
  have he := congrArg Real.log (norm_sq_expPolar_sub t d y s)
  rw [Real.log_pow, Real.log_mul ht.ne' h.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at he
  norm_num at he
  linarith

theorem stream_paired_kernel_m2 (d t s y : ℝ) (hy : 0 < y) (hty : t ≠ y) :
    Real.log ‖expPolar (0 : ℝ) 0 - expPolar y s‖ +
      Real.log ‖expPolar (0 : ℝ) 0 - expPolar y (-s)‖ -
      Real.log ‖expPolar t d - expPolar y s‖ -
      Real.log ‖expPolar t d - expPolar y (-s)‖ =
      kernelW d t s y / 2 := by
  have hn₁ : 0 < kernelN (s-(0:ℝ)) (0-y) :=
    kernelN_pos_of_height_ne_zero _ (by linarith)
  have hn₂ : 0 < kernelN (-s-(0:ℝ)) (0-y) :=
    kernelN_pos_of_height_ne_zero _ (by linarith)
  have hn₃ : 0 < kernelN (s-d) (t-y) :=
    kernelN_pos_of_height_ne_zero _ (sub_ne_zero.mpr hty)
  have hn₄ : 0 < kernelN (-s-d) (t-y) :=
    kernelN_pos_of_height_ne_zero _ (sub_ne_zero.mpr hty)
  rw [log_norm_expPolar_sub _ _ _ _ hn₁, log_norm_expPolar_sub _ _ _ _ hn₂,
    log_norm_expPolar_sub _ _ _ _ hn₃, log_norm_expPolar_sub _ _ _ _ hn₄]
  simp only [sub_zero, zero_sub, zero_add, kernelW, kernelN, kernelDminus, kernelDplus,
    Real.cosh_neg, Real.cos_neg, show -s-d = -(s+d) by ring]
  ring

#print axioms norm_sq_expPolar_sub
#print axioms stream_paired_kernel_m2
end VortexM2
