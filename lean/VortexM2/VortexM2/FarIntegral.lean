import VortexM2.NearIntegral

open MeasureTheory Set Filter
namespace VortexM2

theorem height_minus_correction_le_quad {t : ℝ} (ht : 0 ≤ t) :
    t-correctionH t ≤ t^2/2 := by
  have hder (x : ℝ) : HasDerivAt (fun x => x-correctionH x) (correctionH x) x :=
    (hasDerivAt_id x).sub (correctionH_deriv x)
  have hc : Continuous correctionH := continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hc.intervalIntegrable (μ := volume) (0:ℝ) t)
  have h := intervalIntegral.integral_mono_on ht (hc.intervalIntegrable (μ := volume) 0 t)
    (continuous_id.intervalIntegrable (μ := volume) 0 t)
    (fun x _ => correctionH_le_height x)
  rw [hd] at h
  have hi (x : ℝ) : HasDerivAt (fun q : ℝ => q^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1
    norm_num
  change t-correctionH t-(0-correctionH 0) ≤ ∫ x in (0:ℝ)..t, x at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hi x)
    (continuous_id.intervalIntegrable (μ := volume) 0 t)] at h
  simpa [correctionH] using h

noncomputable def kernelUyCap : ℝ := (51/8:ℝ)*Real.cosh (5*Real.pi)*Real.pi^4

noncomputable def farWeightedEnvelope (s d t : ℝ) : ℝ :=
  |d^2-t^2| * kernelUyCap/s^2 +
    4*d^2*(1+Real.pi^2*5/(2*s)) + farTaylorConstant*(d^3/s^3)

theorem farWeightedEnvelope_nonneg {s d t : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    0 ≤ farWeightedEnvelope s d t := by
  unfold farWeightedEnvelope kernelUyCap farTaylorConstant
  positivity

theorem far_weighted_kernel_bound {s d t y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |Real.exp (-y)*kernelCorrected d t s y| ≤ farWeightedEnvelope s d t := by
  let K := kernelCorrected d t s y
  let A := (d^2-t^2)*kernelUy s y
  let B := 2*(t-correctionH t)*kernelU s y
  let e := Real.exp (-y)
  have hR : |K-A-B| ≤ farTaylorConstant*(d^3/s^3) :=
    far_centered_remainder_uniform hs hsπ hd hfar ht0 ht hy0 hy
  have hU := angular_integrand_conic_majorant hs hsπ hy0 hy
  have hU0 : 0 ≤ kernelU s y := by
    have hN := (show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by simpa [abs_of_pos hs] using hsπ))
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy0) hN.le)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := by
    dsimp [e]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hA : e*|A| ≤ |d^2-t^2| * kernelUyCap/s^2 := by
    have hA' := kernelUy_cone_upper hs hsπ hy0 hy
    dsimp only [A]
    rw [abs_mul, mul_div_assoc]
    exact ((mul_le_of_le_one_left (by positivity : 0 ≤ |d^2-t^2| * |kernelUy s y|) he1).trans
      (mul_le_mul_of_nonneg_left hA' (abs_nonneg _)))
  have hB : e*|B| ≤ 4*d^2*(1+Real.pi^2*5/(2*s)) := by
    have hgap0 : 0 ≤ t-correctionH t := sub_nonneg.mpr (correctionH_le_height t)
    have hgap := height_minus_correction_le_quad ht0
    have hsq := pow_le_pow_left₀ ht0 ht 2
    have hh : 2*(t-correctionH t) ≤ 4*d^2 := by nlinarith
    dsimp only [B]
    simp only [abs_mul, abs_of_nonneg hgap0, abs_of_nonneg hU0,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show e*(2*(t-correctionH t)*kernelU s y) =
      (2*(t-correctionH t))*(e*kernelU s y) by ring]
    exact mul_le_mul hh hU (mul_nonneg he0 hU0) (by positivity)
  have her : e*|K-A-B| ≤ farTaylorConstant*(d^3/s^3) :=
    (mul_le_of_le_one_left (abs_nonneg _) he1).trans hR
  have ht' := (abs_add_le (K-A-B+A) B).trans (add_le_add_right (abs_add_le (K-A-B) A) _)
  rw [show K-A-B+A+B=K by ring] at ht'
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  change e*|K| ≤ _
  have htr := mul_le_mul_of_nonneg_left ht' he0
  rw [mul_add, mul_add] at htr
  unfold farWeightedEnvelope
  linarith only [htr,hA,hB,her]

theorem far_inner_envelope {s d t b : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hd : 0 < d) (hfar : 4*d ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hb : 0 ≤ b) (hb5 : b ≤ 5*s) :
    |innerResidual d s b t| ≤ (5*s)*farWeightedEnvelope s d t := by
  have hD : d ∈ Icc (0:ℝ) Real.pi := ⟨hd.le,by linarith⟩
  have hS : s ∈ Ioc (0:ℝ) Real.pi := ⟨hs,hsπ⟩
  have hm : s ≠ d := by intro h; linarith
  have hp : s ≠ 2*Real.pi-d := by intro h; linarith [Real.pi_pos]
  obtain ⟨hc,hm,hp⟩ := regular_cos_angles hD hS hm hp
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt hc y)
      (kernelN_ne_of_cos_lt hm (t-y)) (kernelN_ne_of_cos_lt hp (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt hc))
  have hF : Continuous (fun y => Real.exp (-y)*kernelCorrected d t s y) :=
    (Real.continuous_exp.comp continuous_neg).mul (hW.sub (continuous_const.mul hU))
  have hh := intervalIntegral.integral_mono_on hb (hF.abs.intervalIntegrable (μ := volume) 0 b)
    ((continuous_const : Continuous (fun _ : ℝ => farWeightedEnvelope s d t)).intervalIntegrable (μ := volume) 0 b)
    (fun y hy => far_weighted_kernel_bound hs hsπ hd.le hfar ht0 ht hy.1 (hy.2.trans hb5))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  exact (intervalIntegral.abs_integral_le_integral_abs (f := fun y => Real.exp (-y)*kernelCorrected d t s y)
    (μ := volume) hb).trans (hh.trans (mul_le_mul_of_nonneg_right hb5 (farWeightedEnvelope_nonneg hs hd.le)))

end VortexM2
#print axioms VortexM2.far_inner_envelope
