import VortexM2.ScalarZeroGraph

namespace VortexM2
open Set Filter
open scoped Topology

theorem rootPolarVertical_nonzero
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    fderiv ℝ (polarStreamResidual G) ((d:ℝ),G d) (0,1) ≠ 0 := by
  dsimp only
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  have hxn : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  obtain ⟨hzero,_,hpos⟩ := clamped_new_center_margin (weightedBanachEquiv x) hxn
  have hG0 (s : ℝ) (hs : s∈Icc 0 Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) s
      rw [← he,hzero]
    · exact (hpos s ht hs.2).le
  have hp := hpos d hd d.2.2
  have hB := Metric.isBounded_ball.subset (patch_subset_unit_ball hzero hpos)
  have hc := polarStreamResidual_contDiff_one g.continuous hB
  have hF : HasFDerivAt (polarStreamResidual G)
    (fderiv ℝ (polarStreamResidual G) ((d:ℝ),G d)) ((d:ℝ),G d) :=
    (hc.differentiable (by norm_num) _).hasFDerivAt
  have heq : (fun t => polarStreamResidual G ((d:ℝ),t)) =ᶠ[𝓝 (G d)]
      unnormalizedResidual G d := by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact polarStreamResidual_eq g.continuous hG0 g.nonnegCap g.cap d.2 ht.le
  have hr := rootResidual_height_derivative_nonzero x hx hz A hA d hd
  have hr' := hr.1.congr_of_eventuallyEq heq
  have hv : HasDerivAt (fun t : ℝ => ((d:ℝ),t)) (0,1) (G d) :=
    (hasDerivAt_const ((G d):ℝ) (d:ℝ)).prodMk (hasDerivAt_id (G d))
  have hfv := hF.comp_hasDerivAt (G d) hv
  have hmatch : (fderiv ℝ (polarStreamResidual G) ((d:ℝ),G d)) (0,1) =
      -boundaryMultiplier G d (G d) := hfv.unique hr'
  rw [hmatch]
  exact hr.2

theorem rootProfile_contDiffAt_interior
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    {d : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) :
    ContDiffAt ℝ 1 (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) d := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  have hxn : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  obtain ⟨hzero,_,hpos⟩ := clamped_new_center_margin (weightedBanachEquiv x) hxn
  have hG0 (s : ℝ) (hs : s∈Icc 0 Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) s
      rw [← he,hzero]
    · exact (hpos s ht hs.2).le
  have hB := Metric.isBounded_ball.subset (patch_subset_unit_ball hzero hpos)
  have hgraph : ∀ᶠ e : ℝ in 𝓝 d, polarStreamResidual G (e,G e) = 0 := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hd] with e he
    have he' : e ∈ Icc (0:ℝ) Real.pi := ⟨he.1.le, he.2.le⟩
    rw [polarStreamResidual_eq g.continuous hG0 g.nonnegCap g.cap he' (hG0 e he')]
    exact newCenter_residualExtension_zero_unnormalized x hx hz ⟨e,he'⟩ he.1
  exact scalarZeroGraph_contDiffAt (polarStreamResidual_contDiff_one g.continuous hB).contDiffAt
    g.continuous.continuousAt hgraph
    (rootPolarVertical_nonzero x hx hz A hA ⟨d,hd.1.le,hd.2.le⟩ hd.1)

#print axioms rootPolarVertical_nonzero
#print axioms rootProfile_contDiffAt_interior
end VortexM2
