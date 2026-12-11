import VortexM2.MfoldGeometry
import VortexM2.PatchWeakEuler

/-!
# General `m`-Fold Rotating 2D Weak Euler Theorem (`m ≥ 1`, Pure 3 Axioms)

Generalizes `PatchFrontierNull`, `CorrectedStreamDerivative`, `PatchZeroExtension`,
`PatchStaticFlux`, and `PatchWeakEuler` from `m = 2` to EVERY integer `m ≥ 1` and ANY
angular velocity `Ω : ℝ`:

1. `patchM_frontier_volume_zero`: `(volume : Measure ℂ) (frontier (patchM m G)) = 0`.
2. `mfoldStream m G Ω z`: the rotating stream function
   `(1 / (2 π)) ∫_{patchM m G} log ‖z - w‖ dw - (Ω / 2) ‖z‖²`.
3. `patchM_weakEuler_of_constant_stream`: for EVERY `m ≥ 1`, every continuous `G` with
   `patchM m G ⊆ Metric.ball 0 1`, and every `Ω : ℝ`, constancy of `mfoldStream m G Ω` on
   `frontier (patchM m G)` implies the full distributional 2D incompressible Euler vorticity
   equation `IsRotatingEulerWeak (patchM m G) Ω` (pure 3 axioms, zero `sorry`).
-/

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace VortexM2
set_option maxHeartbeats 1500000

/-! ### 1. Null measure of `frontier (patchM m G)` for every `m ≥ 1` -/

theorem patchM_frontier_volume_zero {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) :
    (volume : Measure ℂ) (frontier (patchM m G)) = 0 := by
  let D := frontier (patchM m G)
  let Q := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let F : ℂ → ENNReal := D.indicator (fun _ => 1)
  let R := fun θ : ℝ => Real.exp (-(G (phaseM m (polarUnit θ))) / (m : ℝ))
  have hD : MeasurableSet D := isClosed_frontier.measurableSet
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioo
  have hR : Continuous R :=
    Real.continuous_exp.comp
      ((hG.comp ((phaseM_continuous m).comp polarUnit_continuous)).neg.div_const (m : ℝ))
  have hAE : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.1 ≠ R p.2 := by
    have hp : MeasurableSet {p : ℝ × ℝ | p.1 ≠ R p.2} :=
      (measurableSet_eq_fun measurable_fst (hR.measurable.comp measurable_snd)).compl
    apply (Measure.ae_prod_iff_ae_ae hp).2
    apply (Measure.ae_ae_comm (p := fun r θ : ℝ => r ≠ R θ) hp).2
    exact ae_of_all _ (fun θ => by rw [ae_iff]; simp)
  have hzero : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict Q,
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) = 0 := by
    filter_upwards [ae_restrict_mem hQ, ae_restrict_of_ae hAE] with p hp hne
    have hmem : Complex.polarCoord.symm p ∉ D := by
      intro hh
      unfold D at hh
      rw [patchM_frontier_eq hm hG] at hh
      change ‖Complex.polarCoord.symm p‖ = patchRadiusM m G (Complex.polarCoord.symm p) at hh
      have hp0 : 0 < p.1 := hp.1
      rw [complex_polar_as_unit, patchRadiusM, direction_positive_mul hp0,
        direction_unit (polarUnit_norm _), norm_mul, polarUnit_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0] at hh
      exact hne hh
    change ENNReal.ofReal p.1 • D.indicator (fun _ : ℂ => (1 : ENNReal))
      (Complex.polarCoord.symm p) = 0
    rw [indicator_of_not_mem hmem, smul_zero]
  calc
    (volume : Measure ℂ) D = ∫⁻ w : ℂ, F w := by rw [lintegral_indicator hD]; simp
    _ = ∫⁻ p in Q, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) :=
      (Complex.lintegral_comp_polarCoord_symm F).symm
    _ = 0 := by rw [lintegral_congr_ae hzero, lintegral_zero]

/-! ### 2. Rotating stream function, Fréchet derivative, and Lipschitz zero extension -/

noncomputable def mfoldStream (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) (z : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ w in patchM m G, Real.log ‖z - w‖) - (Ω / 2) * ‖z‖ ^ 2

noncomputable def mfoldStreamDerivative (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 / (2 * Real.pi)) • (∫ w in patchM m G, logDerivative (z - w)) - Ω • streamDotCLM z

noncomputable def mfoldStreamZeroExtension (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) : ℂ → ℝ :=
  (patchM m G).indicator (fun z => mfoldStream m G Ω z - mfoldStream m G Ω 1)

noncomputable def mfoldRelativeVelocity (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) (z : ℂ) : ℂ :=
  velocity (patchM m G) Ω 0 z - (Ω : ℂ) * Complex.I * z

theorem mfoldStream_hasFDerivAt {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ) (z : ℂ) :
    HasFDerivAt (mfoldStream m G Ω) (mfoldStreamDerivative m G Ω z) z := by
  have hp := (patchLog_hasFDerivAt (patchM_isOpen hm hG).measurableSet hB z).const_mul
    (1 / (2 * Real.pi))
  have hk := (hasFDerivAt_complex_norm_sq z).const_mul (Ω / 2)
  have H := hp.sub hk
  convert H using 1
  · ext w
    simp only [mfoldStreamDerivative, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, streamDotCLM_apply]
    ring

theorem mfoldStreamDerivative_eval {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ) (z h : ℂ) :
    mfoldStreamDerivative m G Ω z h =
      perpPairCLM h (mfoldRelativeVelocity m G Ω z) := by
  unfold mfoldStreamDerivative mfoldRelativeVelocity
  rw [ContinuousLinearMap.sub_apply,
    patchGradient_eval_biot (patchM_isOpen hm hG).measurableSet hB Ω]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, streamDotCLM_apply, map_sub,
    perpPairCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem mfoldZeroExtension_lipschitz {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patchM m G ⊆ Metric.ball (0 : ℂ) 1) {Ω : ℝ}
    (hfront : ∀ z ∈ frontier (patchM m G), mfoldStream m G Ω z = mfoldStream m G Ω 1) :
    ∃ K : ℝ≥0, LipschitzWith K (mfoldStreamZeroExtension m G Ω) := by
  have hB : Bornology.IsBounded (patchM m G) := Metric.isBounded_ball.subset hsub
  have hvbound : ∀ y ∈ patchM m G, ‖y‖ ≤ 1 := by
    intro y hy
    have h := hsub hy
    rw [Metric.mem_ball, dist_zero_right] at h
    exact h.le
  obtain ⟨C, hC, hV⟩ := velocity_bounded_on_spatial_ball (A := (2 : ℝ))
    (patchM_isOpen hm hG) hvbound Ω
  let K : ℝ≥0 := ⟨2 * (C + |Ω| * 2), by positivity⟩
  refine ⟨K, lipschitzWith_of_closedBall_zeroOutside (R := (2 : ℝ)) ?_ ?_⟩
  · unfold mfoldStreamZeroExtension
    apply indicator_lipschitzOn_of_zero_frontier (convex_closedBall (0 : ℂ) (2 : ℝ))
    · apply (convex_closedBall (0 : ℂ) (2 : ℝ)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun z _ => ((mfoldStream_hasFDerivAt hm hG hB Ω z).sub_const
          (mfoldStream m G Ω 1)).hasFDerivWithinAt)
      intro z hz
      rw [← NNReal.coe_le_coe]
      have hz2 : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
      intro w
      rw [mfoldStreamDerivative_eval hm hG hB Ω, perpPairCLM_apply, Real.norm_eq_abs]
      let v := mfoldRelativeVelocity m G Ω z
      change |v.im * w.re - v.re * w.im| ≤ (K : ℝ) * ‖w‖
      have hv : ‖v‖ ≤ C + |Ω| * 2 := by
        unfold v mfoldRelativeVelocity
        apply (norm_sub_le _ _).trans
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (hV 0 z hz2) (mul_le_mul_of_nonneg_left hz2 (abs_nonneg _))
      calc
        _ ≤ |v.im * w.re| + |v.re * w.im| := abs_sub _ _
        _ = |v.im| * |w.re| + |v.re| * |w.im| := by rw [abs_mul, abs_mul]
        _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ :=
          add_le_add (mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
            (abs_nonneg _) (norm_nonneg _)) (mul_le_mul (Complex.abs_re_le_norm _)
            (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
        _ ≤ (K : ℝ) * ‖w‖ := by
          dsimp [K]
          linarith [mul_le_mul_of_nonneg_right hv (norm_nonneg w)]
    · intro w hw
      rw [hfront w hw.1, sub_self]
  · intro w hw
    apply indicator_of_not_mem _ _
    intro h
    apply hw
    exact Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (hsub h)

theorem patchM_static_flux_zero {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patchM m G ⊆ Metric.ball (0 : ℂ) 1) {Ω : ℝ}
    (hfront : ∀ z ∈ frontier (patchM m G), mfoldStream m G Ω z = mfoldStream m G Ω 1)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (hs : HasCompactSupport φ) :
    (∫ z in patchM m G, fderiv ℝ φ z (mfoldRelativeVelocity m G Ω z)) = 0 := by
  let D := patchM m G
  let g := mfoldStreamZeroExtension m G Ω
  have hD : MeasurableSet D := (patchM_isOpen hm hG).measurableSet
  have hB : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  obtain ⟨K, hK⟩ := mfoldZeroExtension_lipschitz hm hG hsub hfront
  have hae : ∀ᵐ z : ℂ ∂volume, z ∉ frontier (patchM m G) := by
    rw [ae_iff]
    simp only [Classical.not_not, setOf_mem_eq]
    exact patchM_frontier_volume_zero hm hG
  have hEq :
      (fun z => D.indicator (fun w => fderiv ℝ φ w (mfoldRelativeVelocity m G Ω w)) z) =ᵐ[volume]
      (fun z : ℂ => lineDeriv ℝ g z 1 * fderiv ℝ φ z Complex.I -
         lineDeriv ℝ g z Complex.I * fderiv ℝ φ z 1) := by
    filter_upwards [hae] with z hz
    have hd : HasFDerivAt g
        ((patchM m G).indicator (fun x => mfoldStreamDerivative m G Ω x) z) z :=
      hasFDerivAt_indicator_off_frontier (patchM_isOpen hm hG)
        ((mfoldStream_hasFDerivAt hm hG hB Ω z).sub_const (mfoldStream m G Ω 1)) hz
    have hf (v : ℂ) : lineDeriv ℝ g z v =
        ((patchM m G).indicator (fun w => mfoldStreamDerivative m G Ω w) z) v := by
      rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
    rw [hf, hf]
    by_cases hzD : z ∈ D
    · simp only [D] at hzD
      simp only [D, indicator_of_mem hzD, mfoldStreamDerivative_eval hm hG hB Ω,
        perpPairCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, sub_zero, zero_sub]
      rw [fderiv_real_basis_apply]
      ring
    · simp only [D] at hzD
      simp only [D, indicator_of_not_mem hzD, ContinuousLinearMap.zero_apply, zero_mul, sub_zero]
  rw [← integral_indicator hD, integral_congr_ae hEq]
  exact integral_two_mixed_weak_cancel hK hφ hs 1 Complex.I

/-! ### 3. Main general `m ≥ 1` rotating 2D weak Euler theorem -/

/-- For EVERY integer `m ≥ 1`, every continuous profile `G` with `patchM m G ⊆ B(0, 1)`,
and every angular velocity `Ω : ℝ`, constancy of the rotating stream function `mfoldStream m G Ω`
on `frontier (patchM m G)` implies the full distributional 2D incompressible Euler vorticity
equation `IsRotatingEulerWeak (patchM m G) Ω`. -/
theorem patchM_weakEuler_of_constant_stream {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patchM m G ⊆ Metric.ball (0 : ℂ) 1) {Ω : ℝ}
    (hfront : ∀ z ∈ frontier (patchM m G), mfoldStream m G Ω z = mfoldStream m G Ω 1) :
    IsRotatingEulerWeak (patchM m G) Ω := by
  let D := patchM m G
  have hDo : IsOpen D := patchM_isOpen hm hG
  have hD : MeasurableSet D := hDo.measurableSet
  have hB : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  refine ⟨rotating_patch_kernel_integrable hDo hB Ω, ?_⟩
  intro φ hφ hs
  have hI := weakIntegrand_integrable hDo hB Ω hφ hs
  refine ⟨hI, ?_⟩
  let T := pulledTimeDerivative Ω φ
  have hT : Integrable T ((volume : Measure ℝ).prod (volume : Measure ℂ)) :=
    (pulledTimeDerivative_continuous hφ Ω).integrable_of_hasCompactSupport
      (pulledTimeDerivative_compactSupport hs Ω)
  have hAE : ∀ᵐ t : ℝ ∂volume,
      (∫ z : ℂ, weakIntegrand D Ω φ (t, z)) = ∫ y in D, T (t, y) := by
    filter_upwards [hI.prod_right_ae, hT.prod_right_ae] with t ht hTt
    let a := polarUnit (Ω * t)
    let f : ℂ → ℝ := fun z => fderiv ℝ φ (t, z) (1, velocity D Ω t z)
    let S := rotatingSet D Ω t
    let F : ℂ → ℝ := fun y => f (a * y)
    let P : ℂ → ℝ := fun y => fderiv ℝ (pullbackTest Ω φ t) y (mfoldRelativeVelocity m G Ω y)
    have hS : MeasurableSet S := rotatingSet_measurable hD Ω t
    have hweak : (fun z : ℂ => weakIntegrand D Ω φ (t, z)) = S.indicator f := by
      funext z
      by_cases hz : z ∈ S
      · simp only [weakIntegrand, vorticity, f, ← show S = rotatingSet D Ω t from rfl,
          indicator_of_mem hz, one_mul]
      · simp only [weakIntegrand, vorticity, ← show S = rotatingSet D Ω t from rfl,
          indicator_of_not_mem hz, zero_mul]
    have hf : Integrable (S.indicator f) := by rw [← hweak]; exact ht
    let e := unitComplexRotation a (polarUnit_norm _)
    have hFi := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hf
    have hrotate : (S.indicator f) ∘ e = D.indicator F := rotated_indicator_comp D Ω t f
    rw [hrotate] at hFi
    have hF : IntegrableOn F D := (integrable_indicator_iff hD).1 hFi
    have hsplit (y : ℂ) : F y = T (t, y) + P y := by
      unfold F f T P mfoldRelativeVelocity
      rw [velocity_rotating_covariance hD]
      rw [pullbackTest_material_split hφ]
      rw [(pullbackTest_timeDerivative hφ Ω t y).deriv]
      rfl
    have hTi : IntegrableOn (fun y => T (t, y)) D := hTt.integrableOn
    have hP : IntegrableOn P D := by
      have hEq : F - (fun y => T (t, y)) = P := by funext y; simp only [Pi.sub_apply, hsplit]; ring
      rw [← hEq]
      exact hF.sub hTi
    have hzero : (∫ y in D, P y) = 0 :=
      patchM_static_flux_zero hm hG hsub hfront (contDiff_pullback_space hφ Ω t)
        (compactSupport_pullback_space hs Ω t)
    rw [hweak, integral_indicator hS, integral_rotatingSet_comp hD]
    change (∫ y in D, F y) = _
    simp_rw [hsplit]
    rw [integral_add hTi hP, hzero, add_zero]
  rw [integral_prod _ hI, integral_congr_ae hAE]
  have hTres : Integrable T ((volume : Measure ℝ).prod ((volume : Measure ℂ).restrict D)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    exact hT.integrableOn
  rw [integral_integral_swap (f := fun t y => T (t, y)) hTres]
  simp only [T, pulledTimeDerivative_integral_zero hφ hs, integral_zero]

#print axioms patchM_frontier_volume_zero
#print axioms mfoldStream_hasFDerivAt
#print axioms patchM_static_flux_zero
#print axioms patchM_weakEuler_of_constant_stream
end VortexM2
