import VortexM2.ResidualIntegrable

open MeasureTheory
namespace VortexM2

noncomputable def kernelPairSlope (d t s y : ℝ) : ℝ :=
  Real.sinh (t-y)/(kernelDminus d t s y) + Real.sinh (t-y)/(kernelDplus d t s y)

theorem kernelN_ne_of_cos_lt {s : ℝ} (h : Real.cos s < 1) (y : ℝ) :
    kernelN s y ≠ 0 := (sub_pos.mpr (h.trans_le (Real.one_le_cosh y))).ne'

theorem kernelW_deriv_target (d t s y : ℝ)
    (hm : kernelDminus d t s y ≠ 0) (hp : kernelDplus d t s y ≠ 0) :
    HasDerivAt (fun q => kernelW d q s y) (2-kernelPairSlope d t s y) t := by
  have hC := (Real.hasDerivAt_cosh (t-y)).comp t ((hasDerivAt_id t).sub_const y)
  have hM : HasDerivAt (fun q => kernelDminus d q s y) (Real.sinh (t-y)) t := by
    simpa only [kernelDminus, Function.comp_def, id, mul_one] using hC.sub_const (Real.cos (s-d))
  have hP : HasDerivAt (fun q => kernelDplus d q s y) (Real.sinh (t-y)) t := by
    simpa only [kernelDplus, Function.comp_def, id, mul_one] using hC.sub_const (Real.cos (s+d))
  have hh := ((((hasDerivAt_id t).const_mul (2:ℝ)).add_const
    (2*Real.log (kernelN s y))).sub ((Real.hasDerivAt_log hm).comp t hM)).sub
      ((Real.hasDerivAt_log hp).comp t hP)
  convert hh using 1
  unfold kernelPairSlope
  simp only [mul_one, div_eq_mul_inv]
  ring

theorem kernelW_deriv_source (d t s y : ℝ)
    (hN : kernelN s y ≠ 0) (hm : kernelDminus d t s y ≠ 0) (hp : kernelDplus d t s y ≠ 0) :
    HasDerivAt (fun q => kernelW d t s q)
      (2*Real.sinh y/kernelN s y + kernelPairSlope d t s y) y := by
  have hd : HasDerivAt (fun q : ℝ => t-q) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub t
  have hC := (Real.hasDerivAt_cosh (t-y)).comp y hd
  have hM : HasDerivAt (fun q => kernelDminus d t s q) (-Real.sinh (t-y)) y := by
    simpa only [kernelDminus, Function.comp_def, mul_neg, mul_one] using hC.sub_const (Real.cos (s-d))
  have hP : HasDerivAt (fun q => kernelDplus d t s q) (-Real.sinh (t-y)) y := by
    simpa only [kernelDplus, Function.comp_def, mul_neg, mul_one] using hC.sub_const (Real.cos (s+d))
  have hNs : HasDerivAt (kernelN s) (Real.sinh y) y :=
    (Real.hasDerivAt_cosh y).sub_const (Real.cos s)
  have hh := (((((Real.hasDerivAt_log hN).comp y hNs).const_mul (2:ℝ)).const_add (2*t)).sub
    ((Real.hasDerivAt_log hm).comp y hM)).sub ((Real.hasDerivAt_log hp).comp y hP)
  convert hh using 1
  unfold kernelPairSlope
  simp only [div_eq_mul_inv]
  ring

theorem corrected_deriv_target (d t s y : ℝ)
    (hm : kernelDminus d t s y ≠ 0) (hp : kernelDplus d t s y ≠ 0) :
    HasDerivAt (fun q => kernelCorrected d q s y)
      (2-kernelPairSlope d t s y-2*Real.exp (-t)*kernelU s y) t := by
  have h := (kernelW_deriv_target d t s y hm hp).sub
    (((correctionH_deriv t).const_mul (2:ℝ)).mul_const (kernelU s y))
  exact h

theorem weighted_kernelW_deriv_source (d t s y : ℝ)
    (hN : kernelN s y ≠ 0) (hm : kernelDminus d t s y ≠ 0) (hp : kernelDplus d t s y ≠ 0) :
    HasDerivAt (fun q => Real.exp (-q)*kernelW d t s q)
      (Real.exp (-y) * (2*kernelU s y - (2-kernelPairSlope d t s y) - kernelW d t s y)) y := by
  have hh := ((hasDerivAt_id y).neg.exp).mul (kernelW_deriv_source d t s y hN hm hp)
  convert hh using 1
  unfold kernelU
  simp only [mul_neg, mul_one, id, div_eq_mul_inv]
  ring

theorem corrected_inner_derivative_balance (d t s b : ℝ)
    (h0 : Real.cos s < 1) (hminus : Real.cos (s-d) < 1) (hplus : Real.cos (s+d) < 1) :
    (∫ y in (0:ℝ)..b, Real.exp (-y) *
      (2-kernelPairSlope d t s y-2*Real.exp (-t)*kernelU s y)) =
      kernelW d t s 0 - Real.exp (-b)*kernelW d t s b -
      (∫ y in (0:ℝ)..b, Real.exp (-y)*kernelCorrected d t s y) := by
  let U := kernelU s
  let W := kernelW d t s
  let K := kernelCorrected d t s
  let A := fun y : ℝ => 2-kernelPairSlope d t s y-2*Real.exp (-t)*U y
  let w := fun y : ℝ => Real.exp (-y)
  have hN (y : ℝ) : kernelN s y ≠ 0 := kernelN_ne_of_cos_lt h0 y
  have hm (y : ℝ) : kernelDminus d t s y ≠ 0 := kernelN_ne_of_cos_lt hminus (t-y)
  have hp (y : ℝ) : kernelDplus d t s y ≠ 0 := kernelN_ne_of_cos_lt hplus (t-y)
  have hU : Continuous U := continuous_const.add
    (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const) hN)
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (hN y) (hm y) (hp y)).continuousAt
  have hK : Continuous K := hW.sub (continuous_const.mul hU)
  have hs : Continuous (fun y => kernelPairSlope d t s y) := by
    have hh : Continuous (fun y : ℝ => t-y) := continuous_const.sub continuous_id
    have hsi := Real.continuous_sinh.comp hh
    have hc := Real.continuous_cosh.comp hh
    exact (hsi.div (hc.sub continuous_const) hm).add (hsi.div (hc.sub continuous_const) hp)
  have hA : Continuous A := (continuous_const.sub hs).sub (continuous_const.mul hU)
  have hw : Continuous w := Real.continuous_exp.comp continuous_neg
  have hd (y : ℝ) : HasDerivAt (fun q => w q * W q) (-(w y*A y+w y*K y)) y := by
    convert weighted_kernelW_deriv_source d t s y (hN y) (hm y) (hp y) using 1
    simp only [w, A, K, W, U, kernelCorrected, correctionH]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (((hw.mul hA).add (hw.mul hK)).neg.intervalIntegrable (μ := volume) 0 b)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add ((hw.mul hA).intervalIntegrable (μ := volume) 0 b)
      ((hw.mul hK).intervalIntegrable (μ := volume) 0 b)] at hh
  have hh' : -(∫ y in (0:ℝ)..b, w y*A y) - (∫ y in (0:ℝ)..b, w y*K y) =
      w b*W b-W 0 := by
    simpa only [w, neg_zero, Real.exp_zero, one_mul, neg_add_rev, sub_eq_add_neg, add_comm]
      using hh
  change (∫ y in (0:ℝ)..b, w y*A y) = W 0-w b*W b-(∫ y in (0:ℝ)..b,w y*K y)
  linarith

end VortexM2
#print axioms VortexM2.corrected_deriv_target
#print axioms VortexM2.weighted_kernelW_deriv_source

#print axioms VortexM2.corrected_inner_derivative_balance
