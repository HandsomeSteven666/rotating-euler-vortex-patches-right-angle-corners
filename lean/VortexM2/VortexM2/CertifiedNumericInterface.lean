import VortexM2.NumericClosureScalars
import VortexM2.CertifiedTwoCornerGeometry

namespace VortexM2

theorem actualClosure_of_baseline_operator_caps
    (A D0 : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : Function.Injective A) (hGamma : ‖A‖ ≤ preconditionerCap)
    (hOld : ‖newtonDerivative A D0‖ ≤ 8548597254964 / 10000000000000)
    (hRes : ‖newCenter_residualExtension 0‖ ≤ residualCap)
    (hMod : ∀ x∈newCenter_domain, ‖newCenter_derivativeExtension x-D0‖ ≤
      750*oldCenterTotalRadius*(1-Real.log oldCenterTotalRadius)) :
    ∃ x∈newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  refine newCenter_twoCornerGeometry_of_numeric_caps A hA ?_ ?_
  · have hr : 0 ≤ residualCap := by norm_num [residualCap]
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hRes (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hGamma hr))
  · intro x hx
    have h := newtonDerivative_norm_le A D0 (newCenter_derivativeExtension x)
    have h₂ := mul_le_mul_of_nonneg_left (hMod x hx) (norm_nonneg A)
    have hq := top_scalar_contraction_bound (norm_nonneg A) hGamma hOld
    exact (h.trans ((add_le_add_left h₂ _).trans (le_of_eq (by ring)))).trans hq.le

#print axioms actualClosure_of_baseline_operator_caps
end VortexM2
