import VortexM2.DerivativeSplit

namespace VortexM2

noncomputable def kernelUy (s y : ℝ) : ℝ :=
  (1-Real.cosh y*Real.cos s)/(kernelN s y)^2

theorem kernelU_deriv_source (s y : ℝ) (hn : kernelN s y ≠ 0) :
    HasDerivAt (kernelU s) (kernelUy s y) y := by
  have hN : HasDerivAt (kernelN s) (Real.sinh y) y :=
    (Real.hasDerivAt_cosh y).sub_const (Real.cos s)
  have hh := ((Real.hasDerivAt_sinh y).div hN hn).const_add (1:ℝ)
  convert hh using 1
  unfold kernelUy
  congr 1
  unfold kernelN
  linear_combination -(Real.cosh_sq_sub_sinh_sq y)

noncomputable def rayPair (D T s y q : ℝ) : ℝ :=
  Real.cosh (q*T-y)-Real.cos (s+q*D)

noncomputable def rayPairSlope (D T s y q : ℝ) : ℝ :=
  T*Real.sinh (q*T-y)+D*Real.sin (s+q*D)

theorem rayPair_deriv (D T s y q : ℝ) :
    HasDerivAt (rayPair D T s y) (rayPairSlope D T s y q) q := by
  have hT := ((hasDerivAt_id q).mul_const T).sub_const y
  have hD := ((hasDerivAt_id q).mul_const D).const_add s
  have hh := ((Real.hasDerivAt_cosh (q*T-y)).comp q hT).sub
    ((Real.hasDerivAt_cos (s+q*D)).comp q hD)
  convert hh using 1
  simp only [one_mul, rayPairSlope]
  ring

theorem rayPairSlope_deriv (D T s y q : ℝ) :
    HasDerivAt (rayPairSlope D T s y) (T^2*Real.cosh (q*T-y)+D^2*Real.cos (s+q*D)) q := by
  have hT := ((hasDerivAt_id q).mul_const T).sub_const y
  have hD := ((hasDerivAt_id q).mul_const D).const_add s
  have hh := (((Real.hasDerivAt_sinh (q*T-y)).comp q hT).const_mul T).add
    (((Real.hasDerivAt_sin (s+q*D)).comp q hD).const_mul D)
  convert hh using 1
  simp only [one_mul]
  ring

theorem rayPair_at_zero (D T s y : ℝ) : rayPair D T s y 0 = kernelN s y := by
  simp [rayPair, kernelN, Real.cosh_neg]

theorem rayPairSlope_at_zero (D T s y : ℝ) : rayPairSlope D T s y 0 =
    -(T*Real.sinh y)+D*Real.sin s := by
  simp [rayPairSlope, Real.sinh_neg]

noncomputable def pairedLogSlope (D T s y q : ℝ) : ℝ :=
  rayPairSlope (-D) T s y q / rayPair (-D) T s y q +
    rayPairSlope D T s y q / rayPair D T s y q

theorem pairedLogSlope_at_zero (D T s y : ℝ) :
    pairedLogSlope D T s y 0 = -(2*T*Real.sinh y/kernelN s y) := by
  simp only [pairedLogSlope, rayPair_at_zero, rayPairSlope_at_zero, div_eq_mul_inv]
  ring

theorem pairedLogSlope_deriv_zero (D T s y : ℝ) (hn : kernelN s y ≠ 0) :
    HasDerivAt (pairedLogSlope D T s y) (2*(T^2-D^2)*kernelUy s y) 0 := by
  have hM : rayPair (-D) T s y 0 ≠ 0 := by simpa only [rayPair_at_zero] using hn
  have hP : rayPair D T s y 0 ≠ 0 := by simpa only [rayPair_at_zero] using hn
  have hh := ((rayPairSlope_deriv (-D) T s y 0).div (rayPair_deriv (-D) T s y 0) hM).add
    ((rayPairSlope_deriv D T s y 0).div (rayPair_deriv D T s y 0) hP)
  convert hh using 1
  simp only [pairedLogSlope, rayPair_at_zero, rayPairSlope_at_zero, zero_mul, sub_zero, zero_sub,
    add_zero, Real.cosh_neg]
  unfold kernelUy
  field_simp [hn]
  unfold kernelN
  linear_combination
    -(2*T^2)*(Real.cosh_sq_sub_sinh_sq y) +
    (2*D^2)*(Real.sin_sq_add_cos_sq s)

noncomputable def correctedRaySlope (D T s y q : ℝ) : ℝ :=
  2*T-pairedLogSlope D T s y q-2*(Real.exp (-(q*T))*T)*kernelU s y

theorem correctedRaySlope_at_zero (D T s y : ℝ) : correctedRaySlope D T s y 0 = 0 := by
  simp only [correctedRaySlope, pairedLogSlope_at_zero, zero_mul, neg_zero,
    Real.exp_zero, one_mul, kernelU, div_eq_mul_inv]
  ring

theorem correctedRaySlope_deriv_zero (D T s y : ℝ) (hn : kernelN s y ≠ 0) :
    HasDerivAt (correctedRaySlope D T s y)
      (2*(D^2-T^2)*kernelUy s y+2*T^2*kernelU s y) 0 := by
  have hE := (((hasDerivAt_id (0:ℝ)).mul_const T).neg.exp).mul_const T
  have hh := ((pairedLogSlope_deriv_zero D T s y hn).const_sub (2*T)).sub
    ((hE.const_mul 2).mul_const (kernelU s y))
  convert hh using 1
  simp only [correctedRaySlope, id, one_mul, zero_mul, neg_zero, Real.exp_zero]
  ring

theorem corrected_ray_hasDerivAt (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (fun z => kernelCorrected (z*D) (z*T) s y)
      (correctedRaySlope D T s y q) q := by
  have hM := (Real.hasDerivAt_log hm).comp q (rayPair_deriv (-D) T s y q)
  have hP := (Real.hasDerivAt_log hp).comp q (rayPair_deriv D T s y q)
  have hT := (hasDerivAt_id q).mul_const T
  have hc := (correctionH_deriv (q*T)).comp q hT
  have h := ((((hT.const_mul (2:ℝ)).add_const (2*Real.log (kernelN s y))).sub hM).sub hP).sub
    ((hc.const_mul 2).mul_const (kernelU s y))
  convert h using 1
  · funext x
    simp only [kernelCorrected, kernelW, kernelDminus, kernelDplus, rayPair, Function.comp_apply,
      id, mul_neg, sub_eq_add_neg]
  · simp only [correctedRaySlope, pairedLogSlope, div_eq_mul_inv, one_mul]
    ring

end VortexM2
#print axioms VortexM2.correctedRaySlope_deriv_zero
#print axioms VortexM2.corrected_ray_hasDerivAt
