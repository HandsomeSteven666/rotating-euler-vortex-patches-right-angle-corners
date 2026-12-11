import VortexM2.ResidualContinuity
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def coneWeightedUCap : ℝ := kernelUyCap+Real.pi^2+5*Real.pi^3/2

theorem weighted_kernelU_cone_lipschitz {s y z : ℝ} (hs : 0<s) (hsπ : s≤Real.pi)
    (hy : y∈Icc 0 (5*s)) (hz : z∈Icc 0 (5*s)) :
    |Real.exp (-z)*kernelU s z-Real.exp (-y)*kernelU s y| ≤
     (coneWeightedUCap/s^2)*|z-y| := by
  have hN (q : ℝ) : 0<kernelN s q :=
    (show 0<2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y:=q) (by simpa [abs_of_pos hs] using hsπ))
  have hD (q : ℝ) : HasDerivAt (fun a => Real.exp (-a)*kernelU s a)
      (Real.exp (-q)*kernelUy s q-Real.exp (-q)*kernelU s q) q := by
    convert ((hasDerivAt_id q).neg.exp).mul (kernelU_deriv_source s q (hN q).ne') using 1
    simp only [id,mul_one,mul_neg]
    ring
  have hB (q : ℝ) (hq : q∈Icc 0 (5*s)) :
      ‖Real.exp (-q)*kernelUy s q-Real.exp (-q)*kernelU s q‖≤coneWeightedUCap/s^2 := by
    have hUy := kernelUy_cone_upper hs hsπ hq.1 hq.2
    have hU := angular_integrand_conic_majorant hs hsπ hq.1 hq.2
    have hU0 : 0≤kernelU s q :=
      add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hq.1) (hN q).le)
    have hE : Real.exp (-q)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hq.1])
    rw [Real.norm_eq_abs]
    have hb₁ : |Real.exp (-q)*kernelUy s q|≤kernelUyCap/s^2 := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans hUy
    have hb₂ : |Real.exp (-q)*kernelU s q|≤1+Real.pi^2*5/(2*s) := by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hU0)]
      exact hU
    refine ((abs_sub _ _).trans (add_le_add hb₁ hb₂)).trans ?_
    · apply (le_div_iff₀ (by positivity : 0<s^2)).mpr
      have hz : (kernelUyCap/s^2+(1+Real.pi^2*5/(2*s)))*s^2=
          kernelUyCap+s^2+(5*Real.pi^2/2)*s := by field_simp [hs.ne']; ring
      rw [hz]
      unfold coneWeightedUCap
      have hs2 := pow_le_pow_left₀ hs.le hsπ 2
      have hp := mul_le_mul_of_nonneg_left hsπ (show 0≤5*Real.pi^2/2 by positivity)
      linarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun q _ => (hD q).hasDerivWithinAt)
      hB (convex_Icc _ _) hy hz

theorem cone_weightedU_relative {G H : ℝ → ℝ} {s η : ℝ}
    (hs : 0<s) (hsπ : s≤Real.pi) (hg : G s∈Icc 0 (5*s)) (hh : H s∈Icc 0 (5*s))
    (hc : |H s-G s|≤η*s) :
    s*|Real.exp (-(H s))*kernelU s (H s)-Real.exp (-(G s))*kernelU s (G s)|≤coneWeightedUCap*η := by
  have hb := weighted_kernelU_cone_lipschitz hs hsπ hg hh
  have hp : 0 ≤ coneWeightedUCap/s^2 := by unfold coneWeightedUCap kernelUyCap; positivity
  apply (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc hp)) hs.le).trans_eq
  field_simp [hs.ne']
  ring

theorem source_row_profile_difference_bound {G H K : ℝ → ℝ} {d t η Y L : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hK : Measurable K)
    (hd : d∈Icc 0 Real.pi) (ht : 0≤t) (hL : 0≤L) (hη : 0<η)
    (hG0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hH0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGc : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hHc : ∀ s∈Ioc 0 Real.pi, H s≤5*s)
    (hGH : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s)
    (hKc : ∀ s∈Ioc 0 Real.pi, |K s|≤L*s) :
    |unnormalizedSourceRow H K d t-unnormalizedSourceRow G K d t| ≤
      L*Real.pi*(2*(η*Real.pi)*Real.pi+4*logKernelL1Modulus (2*(η*Real.pi))+
        (η*Real.pi)*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)+
        2*|correctionH t| *coneWeightedUCap*η) := by
  let δ := η*Real.pi
  let W := fun s => Real.exp (-(H s))*kernelW d t s (H s)-Real.exp (-(G s))*kernelW d t s (G s)
  let P := fun s => Real.exp (-(H s))*kernelU s (H s)-Real.exp (-(G s))*kernelU s (G s)
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hW : IntervalIntegrable W volume 0 Real.pi :=
    (weightedBoundary_intervalIntegrable hH hd ht hH0 hHY).sub
      (weightedBoundary_intervalIntegrable hG hd ht hG0 hGY)
  have hL1 := weighted_kernelW_L1_bound hG hH hd hd ht ht hδ (by simpa using hδ.le)
    (by simpa using hδ.le) hG0 hH0 hGY hHY
    (fun s hs => (hGH s hs).trans (mul_le_mul_of_nonneg_left hs.2 hη.le))
  have hJ : IntervalIntegrable (fun s => K s*W s) volume 0 Real.pi := by
    have hA := weighted_source_W_integrable hH hK hd ht hL hH0 hHY hHc hKc
    have hB := weighted_source_W_integrable hG hK hd ht hL hG0 hGY hGc hKc
    convert hA.sub hB using 1
    funext s
    dsimp only [W]
    ring
  have hJu : |∫ s in (0:ℝ)..Real.pi, K s*W s| ≤ L*Real.pi*
      (2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hB : IntervalIntegrable (fun s => (L*Real.pi)*|W s|) volume 0 Real.pi := hW.abs.const_mul _
    have hi : (∫ s in (0:ℝ)..Real.pi, |K s*W s|) ≤ ∫ s in (0:ℝ)..Real.pi, (L*Real.pi)*|W s| := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      apply integral_mono_ae hJ.abs.1 hB.1
      have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
      filter_upwards [hAE] with s hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hKc s hs).trans (mul_le_mul_of_nonneg_left hs.2 hL)) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
  have hp : IntervalIntegrable (fun s => K s*P s) volume 0 Real.pi := by
    have hA := weighted_source_U_integrable hH hK hL hH0 hHc hKc
    have hB := weighted_source_U_integrable hG hK hL hG0 hGc hKc
    convert hA.sub hB using 1
    funext s
    dsimp only [P]
    ring
  have hpB : |∫ s in (0:ℝ)..Real.pi, K s*P s|≤ L*coneWeightedUCap*η*Real.pi := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hi : (∫ s in (0:ℝ)..Real.pi, |K s*P s|)≤∫ _ in (0:ℝ)..Real.pi, L*(coneWeightedUCap*η) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      apply integral_mono_ae hp.abs.1 (integrable_const _)
      have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
      filter_upwards [hAE] with s hs
      have hrel := cone_weightedU_relative hs.1 hs.2 ⟨hG0 s hs,hGc s hs⟩ ⟨hH0 s hs,hHc s hs⟩ (hGH s hs)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hKc s hs) (abs_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrel hL)
    refine hi.trans_eq ?_
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  have h1 := source_tangent_intervalIntegrable hG hK hd ht hL hG0 hGY hGc hKc
  have h2 := source_tangent_intervalIntegrable hH hK hd ht hL hH0 hHY hHc hKc
  unfold unnormalizedSourceRow
  rw [←intervalIntegral.integral_sub h2 h1]
  have heq : (fun s => K s*(Real.exp (-(H s))*kernelCorrected d t s (H s))-
       K s*(Real.exp (-(G s))*kernelCorrected d t s (G s))) =
       (fun s => K s*W s- (2*correctionH t)*(K s*P s)) := by
    funext s
    dsimp only [W,P,kernelCorrected]
    ring
  rw [heq,intervalIntegral.integral_sub hJ (hp.const_mul _),intervalIntegral.integral_const_mul]
  have hRest : |(2*correctionH t)*(∫ s in (0:ℝ)..Real.pi, K s*P s)|≤
      (2*|correctionH t|)*(L*coneWeightedUCap*η*Real.pi) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_left hpB (by positivity)
  refine ((abs_sub _ _).trans (add_le_add hJu hRest)).trans_eq ?_
  dsimp only [δ]
  ring

#print axioms weighted_kernelU_cone_lipschitz
#print axioms cone_weightedU_relative
#print axioms source_row_profile_difference_bound
end VortexM2
