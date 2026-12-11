import VortexM2.MissingAngularSmoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
namespace VortexM2

/-- The signed end terms in differentiating the subgraph primitive cancel if its traces agree.
    The movement of the upper boundary must be kept; the two terms need not vanish separately. -/
theorem periodicSubgraphFTC
    {a b : ℝ} (hab : a ≤ b) {U inside boundary : ℝ → ℝ}
    (hU : ContinuousOn U (Icc a b))
    (hd : ∀ s∈Ioo a b, HasDerivAt U (inside s + boundary s) s)
    (hi : IntervalIntegrable inside volume a b) (hb : IntervalIntegrable boundary volume a b)
    (hend : U b = U a) :
    (∫ s in a..b, inside s) = -(∫ s in a..b, boundary s) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hU hd (hi.add hb)
  rw [intervalIntegral.integral_add hi hb,hend,sub_self] at h
  linarith

#print axioms periodicSubgraphFTC
end VortexM2
