import VortexM2.GramCompose
import VortexM2.DozenTrace

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

def E2 (h : oldMultiplierAbs) : Op :=
  oldCenter_diagInv (show (0:ℝ)<57/2500 by norm_num) (fun x => (m2_multiplier_interval h x).1)

theorem pair_two (h : oldMultiplierAbs) (i : Dozen.Id) (f : WeightedBanach) :
    |pair (Dozen.v i) (E2 h f)| ≤ 880 * ‖f‖ := by
  refine control (toll_int (Dozen.ratio_cont i)) (toll_two i) ?_ f
  intro g t ht
  let x : PhaseInterval := ⟨t,ht.1.le,ht.2⟩
  have he : clampPhase t = x := clampPhase_at_interval x
  have hp : continuousNormalizedMultiplier old t ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<57/2500) (m2_multiplier_interval h x).1).ne'
  rw [he,Dozen.v,Dozen.B_eq x.2,toll]
  change _ * (- (continuousNormalizedMultiplier old t)⁻¹ * g.1 x) = _
  field_simp
  dsimp only [x]
  ring

theorem cap_two (h : oldMultiplierAbs) :
    ‖(V Dozen.correction).comp (E2 h)‖ ≤ preconditionerCap := by
  have he : ‖E2 h‖ ≤ 1/(57/2500) :=
    (oldCenter_diag_factorization (show (0:ℝ)<57/2500 by norm_num)
      (fun x => (m2_multiplier_interval h x).1)).2.2.1
  refine (compose Dozen.correction he (by norm_num : (0:ℝ) ≤ 880) ?_ (pair_two h)).trans
    (by norm_num [preconditionerCap])
  intro x
  change (∑ i : Dozen.Id, |Dozen.hat i x|) ≤ 1
  simp_rw [abs_of_nonneg (Dozen.hat_pos _ _)]
  exact Dozen.hat_sum x

#print axioms cap_two

end
end VortexM2.Gram
