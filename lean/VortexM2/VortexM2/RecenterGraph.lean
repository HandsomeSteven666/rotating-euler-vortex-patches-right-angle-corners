import VortexM2.RecenterWeights
import Mathlib.Topology.Order.LeftRight

open Set Filter Topology
namespace VortexM2
noncomputable section

theorem centerZ_continuous_on : ContinuousOn centerZ (Icc 0 Real.pi) := by
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    have h0 : ContinuousWithinAt centerZ (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      simpa [centerZ] using centerZ_tendsto_right
    exact (continuousWithinAt_Ioi_iff_Ici.mp h0).mono fun _ ht => ht.1
  · have hd' : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm hd0)
    have ha : Continuous centerA := continuous_id.mul (continuous_const.sub (continuous_id.div_const _))
    have harg : Continuous centerArg := (continuous_const.mul ha).div_const _
    have hlog := harg.continuousAt.log (centerArg_pos hd' hd.2).ne'
    have hh : (1 - Real.log (centerArg d)) ≠ 0 := by
      have hp := (centerZ_range hd' hd.2).1
      rw [centerZ, if_neg hd0] at hp
      exact (inv_pos.mp hp).ne'
    have hz0 : ContinuousAt (fun y => (1 - Real.log (centerArg y))⁻¹) d :=
      (continuousAt_const.sub hlog).inv₀ hh
    have hEv : centerZ =ᶠ[𝓝 d] fun y => (1 - Real.log (centerArg y))⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show d ∈ ({0} : Set ℝ)ᶜ from hd0)] with y hy
      have hy0 : y ≠ 0 := hy
      simp [centerZ, hy0]
    exact (hz0.congr hEv.symm).continuousWithinAt

def shiftAsReal (d : ℝ) : ℝ :=
  (1-d/(2*Real.pi)) * centerDiffPoly (centerZ d)

theorem shiftAsReal_continuous_on : ContinuousOn shiftAsReal (Icc 0 Real.pi) := by
  have ha : Continuous (fun d : ℝ => 1-d/(2*Real.pi)) :=
    continuous_const.sub (continuous_id.div_const _)
  have hp : Continuous centerDiffPoly :=
    continuous_id.mul ((centerPolynomial_continuous oldCoefficients).sub
      (centerPolynomial_continuous newCoefficients))
  exact ha.continuousOn.mul (hp.comp_continuousOn centerZ_continuous_on)

def recenteringGraph : WeightedGraph := ⟨⟨fun d => shiftAsReal d, shiftAsReal_continuous_on.restrict⟩,
  by change shiftAsReal 0 = 0; simp [shiftAsReal, centerDiffPoly, centerZ]⟩

theorem recenteringGraph_matches (d : PhaseInterval) :
    perturbation recenteringGraph d = newCenter d - oldCenter d := by
  change (d : ℝ) * shiftAsReal d = newCenter d - oldCenter d
  unfold shiftAsReal newCenter oldCenter candidateProfile centerA centerDiffPoly
  ring

theorem recentering_graph_bound_of_pointwise
    (hb : ∀ d : PhaseInterval, 0 < (d : ℝ) →
      |(newCenter d - oldCenter d)/(d : ℝ)| ≤ (1/625000000 : ℝ)) :
    ‖recenteringGraph.1‖ ≤ (1/625000000 : ℝ) := by
  apply (weighted_bound_iff recenteringGraph (by norm_num)).mpr
  intro d hd
  rw [recenteringGraph_matches]
  have h := hb d hd
  rw [abs_div, abs_of_pos hd] at h
  exact h

end
end VortexM2
#print axioms VortexM2.recenteringGraph_matches
#print axioms VortexM2.recentering_graph_bound_of_pointwise
