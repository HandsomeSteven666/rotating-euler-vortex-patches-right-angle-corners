import VortexM2.SourceRowsContinuous

namespace VortexM2
open Set

theorem rootBoundaryMultiplier_nonzero
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    boundaryMultiplier G d (G d) ≠ 0 := by
  dsimp only
  have hdn : d ≠ zeroPhase := fun he => hd.ne' (congrArg Subtype.val he)
  have h := rootMultiplier_ne_zero_of_source_localization x hx hz A hA d hdn
    (source_apply_phaseBumpSeq_norm x hx d hdn)
  intro hm
  apply h
  simp [newCenter_multiplierMap,continuousNormalizedMultiplier,hd.ne',hm]

theorem rootResidual_height_derivative_nonzero
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    HasDerivAt (unnormalizedResidual G d) (-boundaryMultiplier G d (G d)) (G d) ∧
      -boundaryMultiplier G d (G d) ≠ 0 := by
  dsimp only
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hx' : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  obtain ⟨_,_,hp⟩ := clamped_new_center_margin (weightedBanachEquiv x) hx'
  have g := newCenter_goodProfile x hx
  have hb := unnormalizedResidual_height_deriv_balanced g.continuous.measurable d.2
    (hp d hd d.2.2) g.nonnegCap (by norm_num : (0:ℝ) ≤ 5) g.nonneg g.cap g.cone
  have hroot := newCenter_residualExtension_zero_unnormalized x hx hz d hd
  dsimp only at hroot
  rw [hroot,sub_zero] at hb
  exact ⟨hb,neg_ne_zero.mpr (rootBoundaryMultiplier_nonzero x hx hz A hA d hd)⟩

#print axioms rootBoundaryMultiplier_nonzero
#print axioms rootResidual_height_derivative_nonzero
end VortexM2
