import VortexM2.MissingOrbitContinuous
import VortexM2.MissingQuadrantReparam
import VortexM2.StreamResidualBridge

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 3000000

theorem missingStream_trace {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ s ∈ Icc (0 : ℝ) Real.pi, 0 ≤ G s)
    {d t : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    patchStream (missingDisk G) (expPolar (t/2) (d/2)) -
      patchStream (missingDisk G) 1 = -streamTrace G d t / 4 := by
  let S := missingDisk G
  let z := expPolar (t/2) (d/2)
  let f : ℂ → ℝ := fun w => Real.log ‖(1 : ℂ)-w‖ - Real.log ‖z-w‖
  let O := reflectedOrbitSum z
  let e := unitComplexRotation (-1 : ℂ) (by simp)
  have hS : MeasurableSet S := missingDisk_measurable hG
  have hb : Bornology.IsBounded S := Metric.isBounded_ball.subset diff_subset
  have hf₁ := log_norm_integrableOn_of_bounded hS hb 1
  have hfz := log_norm_integrableOn_of_bounded hS hb z
  have hf : IntegrableOn f S := hf₁.sub hfz
  have he (w : ℂ) : e w = -w := by
    change unitComplexRotation (-1 : ℂ) _ w = _
    rw [unitComplexRotation_apply, neg_one_mul]
  have hfSum : IntegrableOn (fun w => f w + f (-w)) S := by
    have hh := integrableOn_comp_of_invariant f S e hS
      (fun w => by rw [he]; exact missingDisk_neg G w) hf
    simpa only [he] using hf.add hh
  have hfConj := integrableOn_comp_of_invariant (fun w => f w + f (-w))
    S Complex.conjLIE hS (missingDisk_conj G) hfSum
  have hO (w : ℂ) : O w =
      (f w + f (-w)) + (f (Complex.conjLIE w) + f (-Complex.conjLIE w)) := by
    simp only [O,reflectedOrbitSum,streamOrbitDifference,f,sub_neg_eq_add]
    ring
  have hOi : IntegrableOn O S := by
    have hh := hfSum.add hfConj
    have hpoint : O = fun w => (f w + f (-w)) +
        (f (Complex.conjLIE w) + f (-Complex.conjLIE w)) := funext hO
    rw [hpoint]
    exact hh
  have hreg : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) (Real.pi/2)),
      ContinuousOn (fun r : ℝ => O ((r : ℂ)*polarUnit θ)) (Icc (cornerRadius G θ) 1) := by
    have hne : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), θ ≠ d/2 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      ae_restrict_of_ae hne] with θ hθ hneq
    exact reflectedOrbitSum_radial_continuous hd0 hdπ hθ.1 hθ.2 (by
      intro h
      apply hneq
      linarith)
  have hquad : (∫ w in S, f w) = ∫ w in S ∩ firstQuadrant, O w := by
    rw [missingDisk_integral_quadrant hG f hf]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => (hO w).symm)
  have horbit :
      (∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s,
        Real.exp (-y)*O (expPolar (y/2) (s/2))) =
      (1/2)*(∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s,
        Real.exp (-y)*kernelW d t s y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le Real.pi_pos.le] at hs
    change (∫ y in (0 : ℝ)..G s, Real.exp (-y)*O (expPolar (y/2) (s/2))) =
      (1/2)*(∫ y in (0 : ℝ)..G s, Real.exp (-y)*kernelW d t s y)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae'
    · have hne : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ t := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with y hy hmem
      have hL : O (expPolar (y/2) (s/2)) = kernelW d t s y/2 := by
        simp only [O,reflectedOrbitSum,expPolar_conj_apply,show -(s/2)=(-s)/2 by ring,z]
        exact streamOrbitDifference_m2 t d y s hmem.1 hy.symm
      rw [hL]
      ring
    · exact ae_of_all _ (fun _ h => by exfalso; linarith [h.1,h.2,h0 s hs])
  have hcomp := missing_quadrant_reparameterize hG h0 O
    (reflectedOrbitSum_measurable z) (hOi.mono_set inter_subset_left) hreg
  change patchStream S z - patchStream S 1 = _
  unfold patchStream streamTrace
  have hsub : (∫ w in S,f w) =
      (∫ w in S,Real.log ‖(1 : ℂ)-w‖) - ∫ w in S, Real.log ‖z-w‖ := by
    exact integral_sub hf₁ hfz
  rw [hquad, hcomp, horbit] at hsub
  linear_combination (1/(2*Real.pi))*hsub

theorem patch_corrected_trace_eq_residual {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ s ∈ Icc (0 : ℝ) Real.pi, 0 ≤ G s)
    {d t Y : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ Y) :
    (patchStream (patch G) (expPolar (t/2) (d/2)) -
      angularVelocity G * ‖expPolar (t/2) (d/2)‖^2 / 2) -
      (patchStream (patch G) 1 - angularVelocity G / 2) =
      unnormalizedResidual G d t / 4 := by
  have hsub : patch G ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    have hp : 0 ≤ G (phase (direction w)) :=
      h0 _ ⟨phase_nonneg _,phase_le_pi _⟩
    have hR : patchRadius G w ≤ 1 := by
      unfold patchRadius
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    exact Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact (show ‖w‖ < patchRadius G w from hw).trans_le hR)
  rw [disk_corrected_stream_difference (patch_isOpen hG).measurableSet hsub ht
    (missingStream_trace hG h0 hd0 hdπ),
    residual_eq_streamTrace_sub hG.measurable hd0 hdπ ht hY
     (fun s hs => h0 _ ⟨hs.1.le,hs.2⟩) hcap]

#print axioms missingStream_trace
#print axioms patch_corrected_trace_eq_residual
end VortexM2
