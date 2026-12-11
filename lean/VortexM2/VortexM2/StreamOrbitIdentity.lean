import VortexM2.StreamKernelIdentity

namespace VortexM2
noncomputable def streamOrbitDifference (z w : ℂ) : ℝ :=
  Real.log ‖(1 : ℂ)-w‖ + Real.log ‖(1 : ℂ)+w‖ -
    Real.log ‖z-w‖ - Real.log ‖z+w‖

theorem expPolar_half_sq (t d : ℝ) :
    expPolar (t/2) (d/2) ^ 2 = expPolar t d := by
  unfold expPolar
  rw [mul_pow, polarUnit_pow]
  norm_num
  rw [show (2 : ℝ) * (d/2)=d by ring]
  congr 1
  rw [pow_two, ← Complex.exp_add]
  congr 1
  ring

theorem expPolar_zero_zero : expPolar (0 : ℝ) 0 = 1 := by
  unfold expPolar
  simp
  apply Complex.ext <;> simp [polarUnit]

theorem streamOrbitDifference_sq {z w : ℂ} (h0 : (1 : ℂ) - w^2 ≠ 0)
    (hzw : z^2 - w^2 ≠ 0) :
    streamOrbitDifference z w =
      Real.log ‖(1 : ℂ) - w^2‖ - Real.log ‖z^2-w^2‖ := by
  have hp₀ : ((1 : ℂ)-w)*((1 : ℂ)+w) ≠ 0 := by
    rwa [show ((1 : ℂ)-w)*((1 : ℂ)+w) = 1 - w^2 by ring]
  have hpz : (z-w)*(z+w) ≠ 0 := by
    rwa [show (z-w)*(z+w) = z^2-w^2 by ring]
  unfold streamOrbitDifference
  rw [paired_log_norm (left_ne_zero_of_mul hp₀) (right_ne_zero_of_mul hp₀)]
  simp only [one_pow]
  rw [show Real.log ‖(1 : ℂ) - w ^ 2‖ - Real.log ‖z-w‖ - Real.log ‖z+w‖ =
      Real.log ‖(1 : ℂ) - w ^ 2‖ - (Real.log ‖z-w‖ + Real.log ‖z+w‖) by ring]
  rw [paired_log_norm (left_ne_zero_of_mul hpz) (right_ne_zero_of_mul hpz)]

theorem streamOrbitDifference_m2 (t d y s : ℝ) (hy : 0 < y) (hty : t ≠ y) :
    streamOrbitDifference (expPolar (t/2) (d/2)) (expPolar (y/2) (s/2)) +
      streamOrbitDifference (expPolar (t/2) (d/2)) (expPolar (y/2) ((-s)/2)) =
      kernelW d t s y / 2 := by
  have h1 (φ : ℝ) : (1 : ℂ) - expPolar y φ ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_expPolar, ← Real.exp_zero] at hn
    have he := Real.exp_injective hn
    linarith
  have h2 (φ : ℝ) : expPolar t d - expPolar y φ ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_expPolar, norm_expPolar] at hn
    have he := Real.exp_injective hn
    exact hty (by linarith)
  have hh (φ : ℝ) :
      streamOrbitDifference (expPolar (t/2) (d/2)) (expPolar (y/2) (φ/2)) =
        Real.log ‖(1 : ℂ)-expPolar y φ‖ - Real.log ‖expPolar t d - expPolar y φ‖ := by
    rw [streamOrbitDifference_sq (by simpa only [expPolar_half_sq] using h1 φ)
      (by simpa only [expPolar_half_sq] using h2 φ), expPolar_half_sq, expPolar_half_sq]
  rw [hh, hh]
  have he := stream_paired_kernel_m2 d t s y hy hty
  rw [expPolar_zero_zero] at he
  linarith

#print axioms streamOrbitDifference_m2
end VortexM2
