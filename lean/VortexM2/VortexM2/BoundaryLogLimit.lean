import VortexM2.BoundaryLogDominated

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem weighted_regularized_boundary_tendsto {W : ℝ→ℝ} {w : ℝ→ℂ}
    (hW : ContinuousOn W (Icc (0:ℝ) Real.pi)) (hw : Continuous w)
    (hi : IntervalIntegrable (fun s => Real.log ‖w s‖) volume 0 Real.pi)
    (hne : ∀ᵐ s ∂(volume:Measure ℝ), s∈Ioc (0:ℝ) Real.pi → w s ≠ 0) :
    Tendsto (fun n => ∫ s in (0:ℝ)..Real.pi, W s*regularizedLog (streamSmoothingScale n) (w s)) atTop
      (𝓝 (∫ s in (0:ℝ)..Real.pi, W s*Real.log ‖w s‖)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hW.norm
  let B := |C|
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => B*(‖Real.log ‖w s‖‖+‖regularizedLog 1 (w s)‖))
  · apply Eventually.of_forall
    intro n
    rw [uIoc_of_le Real.pi_pos.le]
    exact ((hW.mono Ioc_subset_Icc_self).mul
      (((regularizedLog_continuous (streamSmoothingScale_pos n)).comp hw).continuousOn)).aestronglyMeasurable
      measurableSet_Ioc
  · apply Eventually.of_forall
    intro n
    rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [hne] with s hs hmem
    rw [norm_mul]
    have hb : ‖W s‖ ≤ B := (hC ⟨s,Ioc_subset_Icc_self hmem,rfl⟩).trans (le_abs_self _)
    exact mul_le_mul hb
      (regularizedLog_dominated (streamSmoothingScale_pos n) (streamSmoothingScale_le_one n) (hs hmem))
      (norm_nonneg _) (abs_nonneg _)
  · exact (hi.norm.add (((regularizedLog_continuous zero_lt_one).comp hw).norm.intervalIntegrable _ _)).const_mul B
  · rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [hne] with s hs hmem
    exact (regularizedLog_tendsto_log_norm (hs hmem)).const_mul (W s)

theorem initial_boundary_composed_continuous (d t : ℝ) {A : ℝ → ℝ}
    (hA : Continuous A) :
    Continuous (fun s => expPolar (t/2) (d/2)-expPolar (initialNewtonProfile s/2) (A s/2)) := by
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hg := (newCenter_goodProfile 0 hzero).continuous
  apply continuous_const.sub
  unfold expPolar
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hg.div_const _).neg))).mul
    (polarUnit_continuous.comp (hA.div_const _))

theorem initial_other_boundary_log_integrable {d t : ℝ} {A : ℝ → ℝ}
    (hA : Continuous A)
    (harg : ∀ s∈Icc (0:ℝ) Real.pi,
      -(2*Real.pi)<A s/2-d/2 ∧ A s/2-d/2<2*Real.pi ∧ A s/2-d/2≠0) :
    IntervalIntegrable (fun s => Real.log ‖expPolar (t/2) (d/2) -
      expPolar (initialNewtonProfile s/2) (A s/2)‖) volume 0 Real.pi := by
  apply ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le
  have h := (initial_boundary_composed_continuous d t hA).norm.continuousOn (s := Icc (0:ℝ) Real.pi)
  exact Real.continuousOn_log.comp h (fun s hs =>
    norm_ne_zero_iff.mpr (expPolar_sub_ne_of_angle (harg s hs).1 (harg s hs).2.1 (harg s hs).2.2))

#print axioms weighted_regularized_boundary_tendsto
end VortexM2
