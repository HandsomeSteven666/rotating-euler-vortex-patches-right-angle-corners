import VortexM2.CorrectedStreamDerivative
import VortexM2.PatchFrontierNull
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Calculus.MeanValue

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace VortexM2
set_option maxHeartbeats 650000

theorem segment_hits_frontier (D : Set ℂ) {x y : ℂ} (hx : x ∈ D) (hy : y ∉ D) :
    ∃ w ∈ frontier D, w ∈ segment ℝ x y ∧ dist x w ≤ dist x y := by
  let T := Icc (0 : ℝ) 1
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1))
  let f : T → ℂ := fun t => x + (t : ℝ) • (y-x)
  have hf : Continuous f := continuous_const.add (continuous_subtype_val.smul continuous_const)
  let t0 : T := ⟨0,by simp [T]⟩
  let t1 : T := ⟨1,by simp [T]⟩
  have hn : (f ⁻¹' D).Nonempty := ⟨t0, by simpa [f,t0] using hx⟩
  have hu : f ⁻¹' D ≠ univ := by
    intro h
    have H : t1 ∈ f ⁻¹' D := h.symm ▸ mem_univ t1
    exact hy (by simpa [f,t1] using H)
  obtain ⟨t,ht⟩ := nonempty_frontier_iff.2 ⟨hn,hu⟩
  refine ⟨f t,hf.frontier_preimage_subset D ht,?_,?_⟩
  · rw [segment_eq_image_lineMap]
    refine ⟨(t:ℝ),t.2,?_⟩
    rw [AffineMap.lineMap_apply_module]
    change _ = x + (t:ℝ) • (y-x)
    module
  · rw [dist_comm x (f t), dist_eq_norm]
    change ‖x + (t : ℝ) • (y-x) - x‖ ≤ dist x y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, dist_comm x y, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

theorem indicator_lipschitzOn_of_zero_frontier
    {D S : Set ℂ} {f : ℂ → ℝ} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : LipschitzOnWith K f S)
    (hfront : ∀ w ∈ frontier D ∩ S, f w = 0) :
    LipschitzOnWith K (D.indicator f) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxd : x ∈ D
  · by_cases hyd : y ∈ D
    · simpa only [indicator_of_mem hxd,indicator_of_mem hyd] using hf.dist_le_mul x hx y hy
    · obtain ⟨w,hw,hwseg,hwd⟩ := segment_hits_frontier D hxd hyd
      have hws := hS.segment_subset hx hy hwseg
      rw [indicator_of_mem hxd,indicator_of_not_mem hyd,← hfront w ⟨hw,hws⟩]
      exact (hf.dist_le_mul x hx w hws).trans (mul_le_mul_of_nonneg_left hwd K.coe_nonneg)
  · by_cases hyd : y ∈ D
    · obtain ⟨w,hw,hwseg,hwd⟩ := segment_hits_frontier D hyd hxd
      have hws := hS.segment_subset hy hx hwseg
      rw [indicator_of_not_mem hxd,indicator_of_mem hyd,← hfront w ⟨hw,hws⟩,
        dist_comm (f w) (f y), dist_comm x y]
      exact (hf.dist_le_mul y hy w hws).trans (mul_le_mul_of_nonneg_left hwd K.coe_nonneg)
    · simp only [indicator_of_not_mem hxd,indicator_of_not_mem hyd,dist_self]
      positivity

theorem hasFDerivAt_indicator_off_frontier {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} {F : ℂ →L[ℝ] ℝ} {x : ℂ}
    (hf : HasFDerivAt f F x) (hx : x ∉ frontier D) :
    HasFDerivAt (D.indicator f) (D.indicator (fun _ => F) x) x := by
  by_cases hd : x ∈ D
  · rw [indicator_of_mem hd]
    apply hf.congr_of_eventuallyEq
    filter_upwards [hD.mem_nhds hd] with w hw
    exact indicator_of_mem hw f
  · rw [indicator_of_not_mem hd]
    have hcl : x ∉ closure D := by
      intro hc
      apply hx
      rw [frontier,hD.interior_eq]
      exact ⟨hc,hd⟩
    apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with w hw
    exact indicator_of_not_mem (fun h => hw (subset_closure h)) f

#print axioms indicator_lipschitzOn_of_zero_frontier
#print axioms hasFDerivAt_indicator_off_frontier
end VortexM2
