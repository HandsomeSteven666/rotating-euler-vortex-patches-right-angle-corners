import VortexM2.PatchZeroExtension
import VortexM2.MixedWeakCancellation

open Set MeasureTheory Filter
namespace VortexM2
set_option maxHeartbeats 750000

noncomputable def patchRelativeVelocity (G : ℝ → ℝ) (z : ℂ) : ℂ :=
  velocity (patch G) (angularVelocity G) 0 z - (angularVelocity G : ℂ)*Complex.I*z

theorem complex_real_basis_decomp (w : ℂ) : w = w.re • (1 : ℂ) + w.im • Complex.I := by
  apply Complex.ext
  · simp [Complex.real_smul, Complex.mul_re]
  · simp [Complex.real_smul, Complex.mul_im]

theorem fderiv_real_basis_apply (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L w = w.re * L 1 + w.im * L Complex.I := by
  conv_lhs => rw [complex_real_basis_decomp w]
  simp only [map_add, map_smul, smul_eq_mul]

theorem patch_static_flux_zero {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patch G ⊆ Metric.ball (0 : ℂ) 1)
    (hfront : ∀ z ∈ frontier (patch G), correctedPatchStream G z = correctedPatchStream G 1)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (hs : HasCompactSupport φ) :
    (∫ z in patch G, fderiv ℝ φ z (patchRelativeVelocity G z)) = 0 := by
  let D := patch G
  let g := patchStreamZeroExtension G
  have hD : MeasurableSet D := (patch_isOpen hG).measurableSet
  have hB : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  obtain ⟨K,hK⟩ := patchZeroExtension_lipschitz hG hsub hfront
  have hae : ∀ᵐ z : ℂ ∂volume, z ∉ frontier (patch G) := by
    rw [ae_iff]
    simp only [Classical.not_not, setOf_mem_eq]
    exact patch_frontier_volume_zero hG
  have hEq :
      (fun z => D.indicator (fun w => fderiv ℝ φ w (patchRelativeVelocity G w)) z) =ᵐ[volume]
      (fun z : ℂ => lineDeriv ℝ g z 1 * fderiv ℝ φ z Complex.I -
         lineDeriv ℝ g z Complex.I * fderiv ℝ φ z 1) := by
    filter_upwards [hae] with z hz
    have hd := patchZeroExtension_hasFDerivAt_offFrontier hG hB hz
    have hf (v : ℂ) : lineDeriv ℝ g z v =
        ((patch G).indicator (fun w => correctedPatchDerivative G w) z) v := by
      rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
    rw [hf, hf]
    by_cases hzD : z ∈ D
    · simp only [D] at hzD
      simp only [D, indicator_of_mem hzD, correctedPatchDerivative_eval hG hB,
        perpPairCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, sub_zero, zero_sub]
      rw [fderiv_real_basis_apply]
      simp only [patchRelativeVelocity]
      ring
    · simp only [D] at hzD
      simp only [D, indicator_of_not_mem hzD, ContinuousLinearMap.zero_apply, zero_mul, sub_zero]
  rw [← integral_indicator hD, integral_congr_ae hEq]
  exact integral_two_mixed_weak_cancel hK hφ hs 1 Complex.I

#print axioms patch_static_flux_zero
end VortexM2
