import VortexM2.FarKernel

namespace VortexM2

noncomputable def rayPairSecond (D T s y q : ℝ) : ℝ :=
  T^2*Real.cosh (q*T-y)+D^2*Real.cos (s+q*D)

noncomputable def rayPairThird (D T s y q : ℝ) : ℝ :=
  T^3*Real.sinh (q*T-y)-D^3*Real.sin (s+q*D)

theorem rayPairSecond_deriv (D T s y q : ℝ) :
    HasDerivAt (rayPairSecond D T s y) (rayPairThird D T s y q) q := by
  have hT := ((hasDerivAt_id q).mul_const T).sub_const y
  have hD := ((hasDerivAt_id q).mul_const D).const_add s
  have hh := (((Real.hasDerivAt_cosh (q*T-y)).comp q hT).const_mul (T^2)).add
    (((Real.hasDerivAt_cos (s+q*D)).comp q hD).const_mul (D^2))
  convert hh using 1
  simp only [rayPairThird, one_mul]
  ring

noncomputable def logSecond (z p r : ℝ) : ℝ := r/z-(p/z)^2
noncomputable def logThird (z p r w : ℝ) : ℝ := w/z-3*p*r/z^2+2*p^3/z^3

theorem rayLogSlope_deriv (D T s y q : ℝ) (hn : rayPair D T s y q ≠ 0) :
    HasDerivAt (fun x => rayPairSlope D T s y x/rayPair D T s y x)
      (logSecond (rayPair D T s y q) (rayPairSlope D T s y q) (rayPairSecond D T s y q)) q := by
  have hh := (rayPairSlope_deriv D T s y q).div (rayPair_deriv D T s y q) hn
  convert hh using 1
  unfold logSecond rayPairSecond
  field_simp [hn]
  ring

theorem rayLogSecond_deriv (D T s y q : ℝ) (hn : rayPair D T s y q ≠ 0) :
    HasDerivAt (fun x => logSecond (rayPair D T s y x) (rayPairSlope D T s y x) (rayPairSecond D T s y x))
      (logThird (rayPair D T s y q) (rayPairSlope D T s y q)
        (rayPairSecond D T s y q) (rayPairThird D T s y q)) q := by
  have h0 := rayPair_deriv D T s y q
  have h1 := rayPairSlope_deriv D T s y q
  have h2 := rayPairSecond_deriv D T s y q
  have h12 := ((h2.div h0 hn).sub ((h1.div h0 hn).pow 2))
  convert h12 using 1
  unfold logThird rayPairSecond
  field_simp [hn]
  ring

noncomputable def rayLogThird (D T s y q : ℝ) : ℝ :=
  logThird (rayPair D T s y q) (rayPairSlope D T s y q)
        (rayPairSecond D T s y q) (rayPairThird D T s y q)

noncomputable def correctedRaySecond (D T s y q : ℝ) : ℝ :=
  -(logSecond (rayPair (-D) T s y q) (rayPairSlope (-D) T s y q) (rayPairSecond (-D) T s y q)) -
    logSecond (rayPair D T s y q) (rayPairSlope D T s y q) (rayPairSecond D T s y q) +
    2*T^2*Real.exp (-(q*T))*kernelU s y

noncomputable def correctedRayThird (D T s y q : ℝ) : ℝ :=
  -rayLogThird (-D) T s y q-rayLogThird D T s y q-2*T^3*Real.exp (-(q*T))*kernelU s y

theorem correctedRaySlope_deriv (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (correctedRaySlope D T s y) (correctedRaySecond D T s y q) q := by
  have hE := (((hasDerivAt_id q).mul_const T).neg.exp).mul_const T
  have h := (((rayLogSlope_deriv (-D) T s y q hm).add
    (rayLogSlope_deriv D T s y q hp)).const_sub (2*T)).sub
      ((hE.const_mul 2).mul_const (kernelU s y))
  convert h using 1
  simp only [id, one_mul, correctedRaySecond]
  ring

theorem correctedRaySecond_deriv (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (correctedRaySecond D T s y) (correctedRayThird D T s y q) q := by
  have hE := (((hasDerivAt_id q).mul_const T).neg.exp).const_mul (2*T^2)
  have h := (((rayLogSecond_deriv (-D) T s y q hm).neg).sub
    (rayLogSecond_deriv D T s y q hp)).add (hE.mul_const (kernelU s y))
  convert h using 1
  simp only [correctedRayThird, rayLogThird, id, one_mul]
  ring

theorem correctedRaySecond_at_zero (D T s y : ℝ) (hn : kernelN s y ≠ 0) :
    correctedRaySecond D T s y 0 = 2*(D^2-T^2)*kernelUy s y+2*T^2*kernelU s y := by
  have hm : rayPair (-D) T s y 0 ≠ 0 := by simpa only [rayPair_at_zero] using hn
  have hp : rayPair D T s y 0 ≠ 0 := by simpa only [rayPair_at_zero] using hn
  exact (correctedRaySlope_deriv D T s y 0 hm hp).unique (correctedRaySlope_deriv_zero D T s y hn)

end VortexM2
#print axioms VortexM2.correctedRaySecond_deriv
#print axioms VortexM2.correctedRaySecond_at_zero
