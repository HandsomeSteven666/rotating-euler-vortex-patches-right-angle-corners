import VortexM2.NormalizedTraceODE

namespace VortexM2
open Set

/-- The actual recentered profile used for the initial residual, not the unknown root. -/
noncomputable abbrev initialNewtonProfile : ℝ → ℝ :=
  trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv (0 : WeightedBanach))

/-- A globally continuous extension of its unnormalized trace. -/
noncomputable def initialNewtonTrace (d : ℝ) : ℝ :=
  polarStreamResidual initialNewtonProfile (d,initialNewtonProfile d)

theorem initialNewtonTrace_eq {d : ℝ} (hd : d∈Icc (0:ℝ) Real.pi) :
    initialNewtonTrace d = unnormalizedResidual initialNewtonProfile d (initialNewtonProfile d) := by
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  have h0 := (clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)).1
  have hpos (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) : 0 ≤ initialNewtonProfile s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · rw [← he]; change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv 0) 0; rw [h0]
    · exact g.nonneg s ⟨ht,hs.2⟩
  exact polarStreamResidual_eq g.continuous hpos g.nonnegCap g.cap hd (hpos d hd)

theorem initialNewtonTrace_continuous : Continuous initialNewtonTrace := by
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  obtain ⟨h0,_,hp⟩ := clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)
  have hB := Metric.isBounded_ball.subset (patch_subset_unit_ball h0 hp)
  exact (polarStreamResidual_contDiff_one g.continuous hB).continuous.comp
    (continuous_id.prodMk g.continuous)

theorem initial_residual_bound_of_trace_inputs
    {d0 : ℝ} (hd0 : 0 < d0) {C Gp : ℝ → ℝ}
    (hTr : ∀ d∈Ioo d0 Real.pi,
      HasDerivAt initialNewtonTrace (C d-Gp d*initialNewtonTrace d) d)
    (hGp : ∀ d∈Ioo d0 Real.pi, 0 ≤ Gp d)
    (hC : ∀ d∈Ioo d0 Real.pi, |C d/(d*endpointWeight d)| ≤ residualCap)
    (hEnd : ∀ d∈Ioc 0 d0, |initialNewtonTrace d/(d^2*endpointWeight d)| ≤ residualCap) :
    ‖newCenter_residualExtension 0‖ ≤ residualCap := by
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hcap : 0 ≤ residualCap := by norm_num [residualCap]
  have hI := residual_bound_on_interval_of_trace hd0 hcap initialNewtonTrace_continuous hTr hGp hC
    (hEnd d0 ⟨hd0,le_rfl⟩)
  rw [newCenter_residualExtension,dif_pos hzero]
  change ‖(newCenter_residualGraph 0 hzero).1‖ ≤ residualCap
  apply (ContinuousMap.norm_le _ hcap).2
  intro d
  by_cases hp : 0<(d:ℝ)
  · rw [newCenter_residualGraph_apply _ _ _ hp, Real.norm_eq_abs]
    change |unnormalizedResidual initialNewtonProfile d (initialNewtonProfile d)/
      ((d:ℝ)^2*endpointWeight d)| ≤ residualCap
    rw [← initialNewtonTrace_eq d.2]
    by_cases hs : (d:ℝ) ≤ d0
    · exact hEnd d ⟨hp,hs⟩
    · exact hI d ⟨(lt_of_not_ge hs).le,d.2.2⟩
  · have he : d=zeroPhase := Subtype.ext (le_antisymm (le_of_not_gt hp) d.2.1)
    rw [he,show (newCenter_residualGraph 0 hzero).1 zeroPhase=0 from (newCenter_residualGraph 0 hzero).2,
      norm_zero]
    exact hcap

#print axioms initial_residual_bound_of_trace_inputs
end VortexM2
