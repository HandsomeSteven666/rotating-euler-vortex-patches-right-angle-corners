import VortexM2.PatchStaticFlux
import VortexM2.RotatingTestSupport
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory Filter
namespace VortexM2
set_option maxHeartbeats 1500000

theorem patch_weakEuler_of_residual_root {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ s ∈ Icc (0 : ℝ) Real.pi, 0 ≤ G s) (hGzero : G 0 = 0)
    {Y : ℝ} (hY : 0 ≤ Y) (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ Y)
    (hsub : patch G ⊆ Metric.ball (0 : ℂ) 1)
    (hroot : ∀ d ∈ Ioc (0 : ℝ) Real.pi, unnormalizedResidual G d (G d) = 0) :
    IsRotatingEulerWeak (patch G) (angularVelocity G) := by
  let D := patch G
  let Ω := angularVelocity G
  have hDo : IsOpen D := patch_isOpen hG
  have hD : MeasurableSet D := hDo.measurableSet
  have hB : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hfront := patchStream_constant_frontier_of_residual hG h0 hGzero hY hcap hroot
  refine ⟨rotating_patch_kernel_integrable hDo hB Ω,?_⟩
  intro φ hφ hs
  have hI := weakIntegrand_integrable hDo hB Ω hφ hs
  refine ⟨hI,?_⟩
  let T := pulledTimeDerivative Ω φ
  have hT : Integrable T ((volume : Measure ℝ).prod (volume : Measure ℂ)) :=
    (pulledTimeDerivative_continuous hφ Ω).integrable_of_hasCompactSupport
      (pulledTimeDerivative_compactSupport hs Ω)
  have hAE : ∀ᵐ t : ℝ ∂volume,
      (∫ z : ℂ, weakIntegrand D Ω φ (t,z)) = ∫ y in D, T (t,y) := by
    filter_upwards [hI.prod_right_ae, hT.prod_right_ae] with t ht hTt
    let a := polarUnit (Ω*t)
    let V := fun y : ℂ => velocity D Ω 0 y
    let f : ℂ → ℝ := fun z => fderiv ℝ φ (t,z) (1,velocity D Ω t z)
    let S := rotatingSet D Ω t
    let F : ℂ → ℝ := fun y => f (a*y)
    let P : ℂ → ℝ := fun y => fderiv ℝ (pullbackTest Ω φ t) y (patchRelativeVelocity G y)
    have hS : MeasurableSet S := rotatingSet_measurable hD Ω t
    have hweak : (fun z : ℂ => weakIntegrand D Ω φ (t,z)) = S.indicator f := by
      funext z
      by_cases hz : z ∈ S
      · simp only [weakIntegrand,vorticity, f, ← show S = rotatingSet D Ω t from rfl,
          indicator_of_mem hz,one_mul]
      · simp only [weakIntegrand,vorticity, ← show S = rotatingSet D Ω t from rfl,
          indicator_of_not_mem hz,zero_mul]
    have hf : Integrable (S.indicator f) := by rw [← hweak]; exact ht
    let e := unitComplexRotation a (polarUnit_norm _)
    have hFi := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hf
    have hrotate : (S.indicator f) ∘ e = D.indicator F := rotated_indicator_comp D Ω t f
    rw [hrotate] at hFi
    have hF : IntegrableOn F D := (integrable_indicator_iff hD).1 hFi
    have hsplit (y : ℂ) : F y = T (t,y) + P y := by
      unfold F f T
      rw [velocity_rotating_covariance hD]
      rw [pullbackTest_material_split hφ]
      rw [(pullbackTest_timeDerivative hφ Ω t y).deriv]
      rfl
    have hTi : IntegrableOn (fun y => T (t,y)) D := hTt.integrableOn
    have hP : IntegrableOn P D := by
      have hEq : F - (fun y => T (t,y)) = P := by funext y; simp only [Pi.sub_apply,hsplit]; ring
      rw [← hEq]
      exact hF.sub hTi
    have hzero : (∫ y in D, P y) = 0 :=
      patch_static_flux_zero hG hsub hfront (contDiff_pullback_space hφ Ω t)
        (compactSupport_pullback_space hs Ω t)
    rw [hweak, integral_indicator hS, integral_rotatingSet_comp hD]
    change (∫ y in D,F y) = _
    simp_rw [hsplit]
    rw [integral_add hTi hP, hzero, add_zero]
  rw [integral_prod _ hI, integral_congr_ae hAE]
  have hTres : Integrable T ((volume : Measure ℝ).prod ((volume : Measure ℂ).restrict D)) :=
    by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict];
       exact hT.integrableOn
  rw [integral_integral_swap (f := fun t y => T (t,y)) hTres]
  simp only [T,pulledTimeDerivative_integral_zero hφ hs,integral_zero]

#print axioms patch_weakEuler_of_residual_root
end VortexM2
