import VortexM2.SingleCenterNewtonM3M4
import VortexM2.NumericClosureScalars

namespace VortexM2

/-- The raw row estimates enter before multiplication by the Neumann inverse.
Here e bounds the finite defect, s is the unweighted moment, z the maximum
weighted moment, and l the maximum of envelope plus adjacent raw moments. -/
def RowBudget (e s z l S Z : ℝ) : Prop :=
  0 ≤ e ∧ e < 1 ∧ 1 + s / (1 - e) ≤ S ∧ l + e * z / (1 - e) ≤ Z

theorem rowBudget_apply {e s z l S Z e' s' z' l' : ℝ}
    (h : RowBudget e s z l S Z) (he' : e' ≤ e)
    (hs : 0 ≤ s') (hs' : s' ≤ s) (hz : 0 ≤ z') (hz' : z' ≤ z) (hl : l' ≤ l) :
    1 + s' / (1 - e') ≤ S ∧ l' + e' * z' / (1 - e') ≤ Z := by
  obtain ⟨he0, he1, hS, hZ⟩ := h
  have hp := sub_pos.mpr he1
  have hd := sub_le_sub_left he' (1 : ℝ)
  exact ⟨(add_le_add (le_refl (1 : ℝ)) (div_le_div₀ (hs.trans hs') hs' hp hd)).trans hS,
    (add_le_add hl (div_le_div₀ (mul_nonneg he0 (hz.trans hz'))
      (mul_le_mul he' hz' hz he0) hp hd)).trans hZ⟩

/-- Solve the row relation w = u + E w. For Woodbury, w is the row vector
Q⁻¹ΛTf, u = RΛTf and E = I - RQ. The second estimate charges the correction
only on the weighted residual, once, after the adjacent-hat bound. -/
theorem neumann_moment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w u : X} {E : X →L[ℝ] X} {e z : ℝ}
    (h : w - u = E w) (hE : ‖E‖ ≤ e) (he : e < 1) (hu : ‖u‖ ≤ z) :
    ‖w‖ ≤ z / (1-e) ∧ ‖w-u‖ ≤ e*z / (1-e) := by
  have hd := sub_pos.mpr he
  have hc : ‖w-u‖ ≤ e * ‖w‖ :=
    by rw [h]; exact (E.le_opNorm w).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have ht : ‖w‖ ≤ ‖w-u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w-u) u
  have hw : ‖w‖ ≤ z / (1-e) := by
    apply (le_div_iff₀ hd).mpr
    linarith
  refine ⟨hw, hc.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw ((norm_nonneg _).trans hE)

theorem m2_rounded_row_budget :
    RowBudget (4/1000) (204/10) (805/1000) (8527/10000) (43/2) (107/125) := by
  norm_num [RowBudget]

theorem m3_rounded_row_budget :
    RowBudget (3/10000) (3632/1000) (596/1000) (77/100) (464/100) (771/1000) := by
  norm_num [RowBudget]

theorem m4_rounded_row_budget :
    RowBudget (7/10000) (3138/1000) (55/100) (715/1000) (415/100) (716/1000) := by
  norm_num [RowBudget]

/-- Common single-center inequalities, in the order needed to instantiate
single_center_newton_woodbury_exists. The last field records the exact slack. -/
def SingleBudget (a S Z Y b C Γ q slack : ℝ) : Prop :=
  S / a ≤ Γ ∧
  (Z + Γ * (b * Real.pi * Y)) + Γ * (C * radius34 * (1 - Real.log radius34)) ≤ q ∧
  q < 1 ∧ 110 * radius34 * (1 - Real.log radius34) < a ∧
  Γ * Y + q * radius34 ≤ radius34 ∧
  radius34 - (Γ * Y + q * radius34) = slack

theorem m3_rounded_newton_budget :
    SingleBudget (88/1000) (464/100) (771/1000) (24/100000000000)
      (2/3) 700 53 (84/100) (328/100000000000) := by
  have hlog := radius34_log_upper
  unfold radius34 at hlog
  norm_num [SingleBudget, radius34]
  constructor <;> linarith only [hlog, Real.pi_lt_d2]

theorem m4_rounded_newton_budget :
    SingleBudget (114/1000) (415/100) (716/1000) (5/10000000000)
      (1/2) 330 37 (74/100) (75/10000000000) := by
  have hlog := radius34_log_upper
  unfold radius34 at hlog
  norm_num [SingleBudget, radius34]
  constructor <;> linarith only [hlog, Real.pi_lt_d2]

/-- The relaxed scalar test supplies the actual single-center Newton theorem.
Only the operator, differentiability and residual input bounds remain to be supplied. -/
theorem SingleBudget.existsUnique {a S Z Y b C Γ q slack : ℝ}
    (h : SingleBudget a S Z Y b C Γ q slack)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E))
    (D Dinv Sinv P T M : E →L[ℝ] E)
    (ha : 0 < a) (hY : 0 ≤ Y) (hq : 0 ≤ q)
    (hD : Dinv.comp D = ContinuousLinearMap.id ℝ E)
    (hD' : D.comp Dinv = ContinuousLinearMap.id ℝ E)
    (hS : Sinv.comp (ContinuousLinearMap.id ℝ E + P.comp T) = ContinuousLinearMap.id ℝ E)
    (hS' : (ContinuousLinearMap.id ℝ E + P.comp T).comp Sinv = ContinuousLinearMap.id ℝ E)
    (hd : ‖Dinv‖ ≤ 1/a) (hs : ‖Sinv‖ ≤ S)
    (hz : ‖Sinv.comp ((ContinuousLinearMap.id ℝ E - P).comp T)‖ ≤ Z)
    (hm : ‖M‖ ≤ b * Real.pi * Y) (hr : ‖F 0‖ ≤ Y)
    (hf : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      HasFDerivWithinAt F (DF x) (Metric.closedBall 0 radius34) x)
    (hmod : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      ‖DF x - (D.comp (ContinuousLinearMap.id ℝ E + T) - M)‖ ≤
        C * radius34 * (1 - Real.log radius34)) :
    ∃! x : E, x ∈ Metric.closedBall (0 : E) radius34 ∧ F x = 0 := by
  obtain ⟨hg, hcontr, hq1, _, hball, _⟩ := h
  have hs0 := (norm_nonneg _).trans hs
  have hg0 : 0 ≤ Γ := (div_nonneg hs0 ha.le).trans hg
  have hG : ‖Sinv.comp Dinv‖ ≤ Γ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hs hd (norm_nonneg _) hs0).trans ?_)
    simpa only [div_eq_mul_inv, one_mul] using hg
  exact single_center_newton_woodbury_exists F DF D Dinv _ Sinv P T M
    (by norm_num [radius34]) hg0 hY hq hq1 hD hD' hS hS' rfl hf hG
    (add_le_add hz (mul_le_mul hG hm (norm_nonneg _) hg0)) hr hmod hcontr hball

#print axioms neumann_moment
#print axioms SingleBudget.existsUnique
#print axioms rowBudget_apply
#print axioms m2_rounded_row_budget
#print axioms m3_rounded_newton_budget
#print axioms m4_rounded_newton_budget
#print axioms m2_relaxed_selfmap_slack
end VortexM2
