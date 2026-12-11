import VortexM2.MissingStreamTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 600000

noncomputable def correctedPatchStream (G : ℝ → ℝ) (z : ℂ) : ℝ :=
  patchStream (patch G) z - angularVelocity G * ‖z‖^2 / 2

theorem patchStream_isometry_invariant (D : Set ℂ) (hD : MeasurableSet D)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (he : ∀ w, e w ∈ D ↔ w ∈ D) (z : ℂ) :
    patchStream D (e z) = patchStream D z := by
  let F : ℂ → ℝ := D.indicator (fun w => Real.log ‖e z-w‖)
  have H := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F
  have hF : (fun w => F (e w)) = D.indicator (fun w => Real.log ‖z-w‖) := by
    funext w
    change D.indicator _ (e w) = D.indicator _ w
    by_cases hw : w ∈ D
    · rw [indicator_of_mem ((he w).2 hw), indicator_of_mem hw, ← e.map_sub, e.norm_map]
    · rw [indicator_of_not_mem (fun h => hw ((he w).1 h)), indicator_of_not_mem hw]
  rw [hF, integral_indicator hD] at H
  unfold F at H
  rw [integral_indicator hD] at H
  unfold patchStream
  rw [← H]

theorem correctedPatchStream_invariant {G : ℝ → ℝ} (hG : Continuous G)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (he : ∀ w, e w ∈ patch G ↔ w ∈ patch G) (z : ℂ) :
    correctedPatchStream G (e z) = correctedPatchStream G z := by
  unfold correctedPatchStream
  rw [patchStream_isometry_invariant _ (patch_isOpen hG).measurableSet e he, e.norm_map]

theorem invariant_frontier {D : Set ℂ} (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (he : ∀ w, e w ∈ D ↔ w ∈ D) (z : ℂ) :
    e z ∈ frontier D ↔ z ∈ frontier D := by
  change z ∈ e.toHomeomorph ⁻¹' frontier D ↔ z ∈ frontier D
  rw [e.toHomeomorph.preimage_frontier, show e.toHomeomorph ⁻¹' D = D from Set.ext he]

theorem boundary_quadrant_trace {G : ℝ → ℝ} (hG : Continuous G) {z : ℂ}
    (hz : z ∈ frontier (patch G)) (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    ∃ d ∈ Icc (0 : ℝ) Real.pi, z = expPolar (G d/2) (d/2) := by
  let θ := Complex.arg z
  have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr him
  have hθπ : θ ≤ Real.pi/2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl hre)
  let d := 2*θ
  have hd : d ∈ Icc (0 : ℝ) Real.pi := ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have hzrep : z = (‖z‖ : ℂ) * polarUnit θ := by
    apply Complex.ext
    · rw [scaledPolar_re]; exact (Complex.norm_mul_cos_arg z).symm
    · rw [scaledPolar_im]; exact (Complex.norm_mul_sin_arg z).symm
  have hn : ‖z‖ = patchRadius G z := by
    rw [patch_frontier_eq hG] at hz
    exact hz
  have hnorm : 0 < ‖z‖ := hn ▸ Real.exp_pos _
  have hdir : direction z = polarUnit θ := by
    conv_lhs => rw [hzrep]
    rw [direction_positive_mul hnorm, direction_unit (polarUnit_norm _)]
  have hphase : phase (direction z) = d := by
    rw [hdir]
    have h := phase_polar (θ := θ) (by rwa [abs_of_nonneg hθ0])
    simpa only [polarUnit, abs_of_nonneg hθ0, d] using h
  refine ⟨d,hd,?_⟩
  have hn' : ‖z‖ = Real.exp (-(G d/2)) := by
    rw [hn, patchRadius, hphase, neg_div]
  unfold expPolar
  exact hzrep.trans (by rw [hn', show d/2=θ by dsimp [d]; ring])

theorem patchStream_constant_frontier_of_residual {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ s ∈ Icc (0 : ℝ) Real.pi, 0 ≤ G s) (hGzero : G 0 = 0)
    {Y : ℝ} (hY : 0 ≤ Y) (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ Y)
    (hroot : ∀ d ∈ Ioc (0 : ℝ) Real.pi, unnormalizedResidual G d (G d) = 0) :
    ∀ z ∈ frontier (patch G), correctedPatchStream G z = correctedPatchStream G 1 := by
  have hquad (z : ℂ) (hz : z ∈ frontier (patch G)) (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
      correctedPatchStream G z = correctedPatchStream G 1 := by
    obtain ⟨d,hd,hz'⟩ := boundary_quadrant_trace hG hz hre him
    rcases eq_or_lt_of_le hd.1 with H | H
    · rw [← H, hGzero, zero_div, expPolar_zero_zero] at hz'
      rw [hz']
    · have hh := patch_corrected_trace_eq_residual hG h0 hd.1 hd.2 (h0 _ hd) hY hcap
      rw [hroot d ⟨H,hd.2⟩, zero_div] at hh
      rw [hz']
      unfold correctedPatchStream
      simpa only [norm_one, one_pow, mul_one, sub_eq_zero] using hh
  let e := unitComplexRotation (-1 : ℂ) (by simp)
  let c := Complex.conjLIE
  have he (w : ℂ) : e w = -w := by
    change unitComplexRotation (-1 : ℂ) _ w = _
    rw [unitComplexRotation_apply, neg_one_mul]
  have hep (w : ℂ) : e w ∈ patch G ↔ w ∈ patch G := by rw [he, patch_central G w]
  have hcp (w : ℂ) : c w ∈ patch G ↔ w ∈ patch G := patch_conj G w
  have half (w : ℂ) (hw : w ∈ frontier (patch G)) (hre : 0 ≤ w.re) :
      correctedPatchStream G w = correctedPatchStream G 1 := by
    by_cases him : 0 ≤ w.im
    · exact hquad w hw hre him
    · have hc := hquad (c w) ((invariant_frontier c hcp w).2 hw)
        (by simpa only [c, Complex.conjLIE_apply, Complex.conj_re] using hre)
        (by simp only [c, Complex.conjLIE_apply, Complex.conj_im]; linarith)
      rwa [correctedPatchStream_invariant hG c hcp w] at hc
  intro z hz
  by_cases hre : 0 ≤ z.re
  · exact half z hz hre
  · have h := half (e z) ((invariant_frontier e hep z).2 hz)
      (by rw [he,Complex.neg_re]; linarith)
    rwa [correctedPatchStream_invariant hG e hep z] at h

#print axioms patchStream_constant_frontier_of_residual
end VortexM2
