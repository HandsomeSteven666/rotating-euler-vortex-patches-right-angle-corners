import VortexM2.RankLeft
import VortexM2.M2LocalClosure

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}

theorem principal_cap (h : oldMultiplierAbs) (hq : ‖m2T h‖ ≤ 3) :
    ‖oldCenter_principalDerivative‖ ≤ 8/5 := by
  have hm : ‖oldCenter_multiplierMap‖ ≤ 2/5 := by
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 2/5)).mpr
    intro x
    obtain ⟨h₀,h₁⟩ := m2_multiplier_interval h x
    rw [Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 57/2500).trans h₀)]
    exact h₁
  have hd : ‖oldCenter_diagOp‖ ≤ 2/5 :=
    (weightedMultiply_norm _).trans (by rw [norm_neg]; exact hm)
  have htwo := (oldCenter_diag_factorization (by norm_num : (0:ℝ)<57/2500)
    (fun d => (m2_multiplier_interval h d).1)).2.1
  have heq : oldCenter_sourceGraphOperator = oldCenter_diagOp.comp (m2T h) := by
    rw [m2T,← ContinuousLinearMap.comp_assoc,htwo]
    rfl
  have hs : ‖oldCenter_sourceGraphOperator‖ ≤ (2:ℝ)/5*3 := by
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd hq (norm_nonneg (m2T h)) (by norm_num))
  refine (norm_sub_le oldCenter_sourceGraphOperator (weightedMultiply oldCenter_multiplierMap)).trans ?_
  exact (add_le_add hs ((weightedMultiply_norm _).trans hm)).trans (by norm_num)

theorem corrected {D E M : Op} (hD : E.comp D = identity)
    (hz : ‖identity - V.comp (identity+T)‖ ≤ 107/125)
    (hc : ‖V.comp E‖ ≤ preconditionerCap)
    (hm : ‖M‖ ≤ Real.pi * (26 / 10000000000)) :
    ‖newtonDerivative (V.comp E) (D.comp (identity+T) - M)‖ ≤ 85601/100000 := by
  have he : newtonDerivative (V.comp E) (D.comp (identity+T) - M) =
      identity - V.comp (identity+T) + (V.comp E).comp M := by
    apply ContinuousLinearMap.ext
    intro x
    change x - V (E (D ((identity+T) x) - M x)) =
      x - V ((identity+T) x) + V (E (M x))
    have hl : E (D ((identity+T) x)) = (identity+T) x := DFunLike.congr_fun hD _
    rw [map_sub,hl,map_sub]
    abel
  rw [he]
  refine (norm_add_le (identity - V.comp (identity+T)) ((V.comp E).comp M)).trans ((add_le_add hz ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hc hm (norm_nonneg M) (by norm_num [preconditionerCap])))).trans ?_)
  norm_num [preconditionerCap]
  linarith only [Real.pi_lt_d2]

end
end VortexM2.Rank
