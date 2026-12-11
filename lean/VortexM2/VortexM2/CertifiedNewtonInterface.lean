import VortexM2.DerivativeProfileContinuity
import VortexM2.ActualNewtonBridge
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem newCenter_residualZeros_of_numeric_caps
    (A : WeightedBanach →L[ℝ] WeightedBanach) (hA : Function.Injective A)
    (hδ : ‖A (newCenter_residualExtension 0)‖≤preconditionerCap*residualCap)
    (hcap : ∀ x∈newCenter_domain, ‖newtonDerivative A (newCenter_derivativeExtension x)‖≤contractionCap) :
    ∃! x, x∈newCenter_domain ∧ newCenter_residualExtension x=0 :=
  newCenter_residualZeros_of_derivative_caps A hA newCenter_derivative_norm_continuity hδ hcap

theorem newCenter_unnormalized_root_of_numeric_caps
    (A : WeightedBanach →L[ℝ] WeightedBanach) (hA : Function.Injective A)
    (hδ : ‖A (newCenter_residualExtension 0)‖≤preconditionerCap*residualCap)
    (hcap : ∀ x∈newCenter_domain, ‖newtonDerivative A (newCenter_derivativeExtension x)‖≤contractionCap) :
    ∃ x∈newCenter_domain, ∀ d : PhaseInterval, 0<(d:ℝ) →
      let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
      unnormalizedResidual G d (G d)=0 := by
  obtain ⟨x,⟨hx,hzero⟩,_⟩ := newCenter_residualZeros_of_numeric_caps A hA hδ hcap
  exact ⟨x,hx,fun d hd => newCenter_residualExtension_zero_unnormalized x hx hzero d hd⟩

#print axioms newCenter_residualZeros_of_numeric_caps
#print axioms newCenter_unnormalized_root_of_numeric_caps
end VortexM2
