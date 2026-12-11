import VortexM2.RegularizedOrbitIBP

open MeasureTheory Set
namespace VortexM2

theorem expPolar_add_pi (y q : ℝ) : expPolar y (q+Real.pi) = -expPolar y q := by
  unfold expPolar
  rw [← mul_neg]
  congr 1
  apply Complex.ext <;> simp [polarUnit,Real.cos_add_pi,Real.sin_add_pi]

theorem expPolar_pi_sub (y q : ℝ) : expPolar y (Real.pi-q) = -Complex.conjLIE (expPolar y q) := by
  rw [expPolar_conj_apply,show Real.pi-q=(-q)+Real.pi by ring,expPolar_add_pi]

theorem regularized_missing_four_sector {G : ℝ→ℝ} (hG : Continuous G)
    (hG0 : ∀ s∈Icc (0:ℝ) Real.pi, 0 ≤ G s) {ε : ℝ} (he : 0<ε) (z v : ℂ) :
    let f := fun w => regularizedLogDerivative ε (z-w) v
    (∫ w in missingDisk G, f w) =
      (1/4)*(∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..G s,
        Real.exp (-y)*
        (f (expPolar (y/2) (s/2)) + f (expPolar (y/2) ((s+2*Real.pi)/2)) +
          f (expPolar (y/2) ((-s)/2)) + f (expPolar (y/2) ((2*Real.pi-s)/2)))) := by
  intro f
  have hf : Continuous f := ((regularizedLogDerivative_continuous he).comp
    (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hi : IntegrableOn f (missingDisk G) := (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) 1)).mono_set (diff_subset.trans Metric.ball_subset_closedBall)
  let O := fun w => (f w + f (-w)) + (f (Complex.conjLIE w) + f (-Complex.conjLIE w))
  have hO : Continuous O := (hf.add (hf.comp continuous_neg)).add
    ((hf.comp Complex.conjLIE.continuous).add (hf.comp Complex.conjLIE.continuous.neg))
  have hOi : IntegrableOn O (missingDisk G ∩ firstQuadrant) :=
    (hO.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      (inter_subset_left.trans (diff_subset.trans Metric.ball_subset_closedBall))
  have hreg : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) (Real.pi/2)),
      ContinuousOn (fun r : ℝ => O ((r : ℂ)*polarUnit θ))
        (Icc (cornerRadius G θ) 1) := ae_of_all _ fun θ =>
    (hO.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  rw [missingDisk_integral_quadrant hG f hi]
  change (∫ w in missingDisk G ∩ firstQuadrant, O w) = _
  rw [missing_quadrant_reparameterize hG hG0 O hO.measurable hOi hreg]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => intervalIntegral.integral_congr (fun y _ => ?_))
  have h₁ : (s+2*Real.pi)/2=s/2+Real.pi := by ring
  have h₂ : (-s)/2=-(s/2) := by ring
  have h₃ : (2*Real.pi-s)/2=Real.pi-s/2 := by ring
  rw [h₁,h₂,h₃,expPolar_add_pi,← expPolar_conj_apply,expPolar_pi_sub]
  unfold O
  ring

theorem initial_smoothed_missing_to_boundary {ε : ℝ} (he : 0<ε) (z : ℂ) :
    (∫ w in missingDisk initialNewtonProfile,
      regularizedLogDerivative ε (z-w) ((1/2:ℂ)*Complex.I*z)) =
    (1/4)*(∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        signedRegPolarSource ε z (s,initialNewtonProfile s)) := by
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  have h0 := (clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)).1
  have hpos (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) : 0 ≤ initialNewtonProfile s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · rw [← he]
      change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv 0) 0
      rw [h0]
    · exact g.nonneg s ⟨ht,hs.2⟩
  rw [regularized_missing_four_sector g.continuous hpos he]
  congr 1
  rw [← initial_regularized_four_sector_ibp he z]
  refine intervalIntegral.integral_congr (fun s _ => intervalIntegral.integral_congr (fun y _ => ?_))
  unfold regOrbitDensity regAngularDensity
  ring

#print axioms initial_smoothed_missing_to_boundary
end VortexM2
