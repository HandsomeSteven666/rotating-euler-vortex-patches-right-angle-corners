import VortexM2.DiskAngularGradientZero

namespace VortexM2

theorem logNorm_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w‖) (logDerivative z) z := by
  have h := ((hasFDerivAt_complex_norm_sq z).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_mul (1/2 : ℝ)
  convert h using 1
  · funext w
    rw [Real.log_pow]
    push_cast
    ring
  · ext w
    simp only [logDerivative, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem streamDot_transfer_rotation (z w : ℂ) :
    streamDotCLM (z-w) ((1/2:ℂ)*Complex.I*z) =
      streamDotCLM (z-w) ((1/2:ℂ)*Complex.I*w) := by
  simp only [streamDotCLM_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im,Complex.I_re, Complex.I_im,Complex.div_re,Complex.div_im]
  norm_num
  ring

theorem logDerivative_transfer_rotation (z w : ℂ) :
    logDerivative (z-w) ((1/2:ℂ)*Complex.I*z) =
      logDerivative (z-w) ((1/2:ℂ)*Complex.I*w) := by
  simp only [logDerivative,ContinuousLinearMap.smul_apply]
  rw [streamDot_transfer_rotation z w]


theorem logNorm_sourceAngular_hasDerivAt (z : ℂ) (y s : ℝ)
    (hneq : z ≠ expPolar (y/2) (s/2)) :
    let w := expPolar (y/2) (s/2)
    HasDerivAt (fun x : ℝ => Real.log ‖z - expPolar (y/2) (x/2)‖)
      (-(logDerivative (z-w) ((1/2:ℂ)*Complex.I*z))) s := by
  intro w
  have hpos : HasDerivAt (fun x : ℝ => expPolar (y/2) (x/2))
      ((1/2:ℂ)*Complex.I*w) s := by
    have h := ((polarUnit_hasDerivAt (s/2)).scomp s ((hasDerivAt_id s).div_const 2)).const_mul
      ((Real.exp (-(y/2)) : ℝ) : ℂ)
    convert h using 1
    simp only [w,expPolar,Complex.real_smul]
    push_cast
    ring
  have hz := (hasDerivAt_const (x:=s) z).sub hpos
  have h := HasFDerivAt.comp_hasDerivAt s
    (f := fun x => z - expPolar (y/2) (x/2)) (logNorm_hasFDerivAt (sub_ne_zero.mpr hneq)) hz
  rw [logDerivative_transfer_rotation z w]
  change HasDerivAt _ (-(logDerivative (z-w) ((1/2:ℂ)*Complex.I*w))) s
  simpa only [zero_sub,map_neg] using h

theorem regularizedLog_sourceAngular_hasDerivAt {ε : ℝ} (he : 0<ε) (z : ℂ) (y s : ℝ) :
    let w := expPolar (y/2) (s/2)
    HasDerivAt (fun x : ℝ => regularizedLog ε (z - expPolar (y/2) (x/2)))
      (-(regularizedLogDerivative ε (z-w) ((1/2:ℂ)*Complex.I*z))) s := by
  intro w
  have hpos : HasDerivAt (fun x : ℝ => expPolar (y/2) (x/2))
      ((1/2:ℂ)*Complex.I*w) s := by
    have h := ((polarUnit_hasDerivAt (s/2)).scomp s ((hasDerivAt_id s).div_const 2)).const_mul
      ((Real.exp (-(y/2)) : ℝ) : ℂ)
    convert h using 1
    simp only [w,expPolar,Complex.real_smul]
    push_cast
    ring
  have hz := (hasDerivAt_const (x:=s) z).sub hpos
  have h := HasFDerivAt.comp_hasDerivAt s (f := fun x => z - expPolar (y/2) (x/2))
    (regularizedLog_hasFDerivAt he (z-w)) hz
  have hEq : regularizedLogDerivative ε (z-w) ((1/2:ℂ)*Complex.I*z) =
      regularizedLogDerivative ε (z-w) ((1/2:ℂ)*Complex.I*w) := by
    simp only [regularizedLogDerivative, ContinuousLinearMap.smul_apply]
    rw [streamDot_transfer_rotation z w]
  rw [hEq]
  simpa only [zero_sub,map_neg] using h

#print axioms logNorm_sourceAngular_hasDerivAt
#print axioms regularizedLog_sourceAngular_hasDerivAt
end VortexM2
