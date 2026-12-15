import VortexM2.AngleResidual
import VortexM2.DozenMoment
import VortexM2.InitialProfileIncreasing
import VortexM2.InitialProfileSmooth
import VortexM2.FullDerivativeModulus
import VortexM2.RidgeNodes

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

theorem mono2 : MonotoneOn initialNewtonProfile (Icc 0 Real.pi) := by
  have hc := (newCenter_goodProfile 0 (by simp [radius])).continuous
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact initialNewtonProfile_contDiffOn.differentiableOn le_rfl
  rw [interior_Icc]
  exact fun _ hx => initial_profile_deriv_nonneg hx.1 hx.2

theorem plain (cs : List ℚ) (hs : s ∈ Icc 0 Real.pi) :
    Low.graph cs 0 s = candidateProfile cs s := by
  change clampedCandidate cs s + extendedPerturbation
    (weightedBanachEquiv (0:WeightedBanach)) s = candidateProfile cs s
  rw [show clampedCandidate cs s = candidateProfile cs s from
    clampedCandidate_matches cs (⟨s,hs⟩ : PhaseInterval)]
  simp [extendedPerturbation,weightedBanachEquiv]

theorem diff2 (hs : s ∈ Icc 0 Real.pi) :
    |Scalar.old s - initialNewtonProfile s| ≤ 1/1000000 := by
  have ha := extendedPerturbation_abs_le (weightedBanachEquiv oldCenter_shift) hs.1
  change _ ≤ ‖oldCenter_shift‖*s at ha
  have hh := newCenter_trialProfile_eq_oldCenter_shift 0 hs
  rw [add_zero] at hh
  change initialNewtonProfile s = Scalar.old s +
    extendedPerturbation (weightedBanachEquiv oldCenter_shift) s at hh
  rw [hh,sub_add_cancel_left,abs_neg]
  exact ha.trans ((mul_le_mul oldCenter_shift_norm_le hs.2 hs.1 (by norm_num)).trans
    (by linarith [Real.pi_lt_four]))

end
end VortexM2.Crest
