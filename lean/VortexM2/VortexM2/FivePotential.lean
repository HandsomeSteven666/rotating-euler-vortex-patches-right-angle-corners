import VortexM2.FiveLayer

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem top_potential (w : Cone L U M κ) (hg : G ∈ strip L U)
    (ht : gate ≤ G Real.pi) :
    potential 5 G Real.pi (G Real.pi) ≤ rectPotential (2/((5:ℕ):ℝ)) (G Real.pi) + tollValue := by
  let t := G Real.pi
  have hpos : 0 ≤ t := by unfold t; exact (by norm_num [gate] : 0 ≤ gate).trans ht
  have hM : t ≤ M := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  obtain ⟨hi,he⟩ := layer_integral 5 w hg hpos (right_mem_Icc.mpr Real.pi_pos.le)
  let F := layer 5 G t Real.pi
  have hz : F =ᵐ[heightMeasure M] (Ioc 0 t).indicator F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
      measurableSet_Ioc] with y hy
    by_cases h : y ∈ Ioc 0 t
    · rw [indicator_of_mem h]
    rw [indicator_of_not_mem h]
    change (∫ s, slice 5 G t Real.pi (s,y) ∂Sector.μ) = 0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Real.pi)
      measurableSet_Ioc] with s hs
    have h' : (s,y) ∉ heightSubgraph G := fun u => h ⟨hy.1,le_trans u (hg.2 hs.2)⟩
    simp only [slice,indicator_of_not_mem h',Pi.zero_apply]
  have hs : Ioc (0:ℝ) t ⊆ Ioc 0 M := Ioc_subset_Ioc_right hM
  have hi' : Integrable F (heightMeasure t) := IntegrableOn.mono_set hi hs
  have hc : Integrable (fun y => weight 5 y*y) (heightMeasure t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpos).mp
      (((weight_cont 5).mul continuous_id').intervalIntegrable _ _)
  have hne : ∀ᵐ y ∂heightMeasure t, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have ha : F ≤ᵐ[heightMeasure t] fun y => 4*Real.pi*(weight 5 y*y) + toll y := by
    filter_upwards [hne,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 t)
      measurableSet_Ioc] with y hne hy
    exact at_layer hg.2 ht hy hne.symm
  have hq := fee_int ht
  have hu := integral_mono_ae hi' ((hc.const_mul (4*Real.pi)).add hq.1) ha
  simp only [Pi.add_apply] at hu
  rw [integral_add (hc.const_mul (4*Real.pi)) hq.1,integral_const_mul,rect_total (by decide : 1 ≤ 5) hpos,hq.2] at hu
  rw [he,integral_congr_ae hz,integral_indicator measurableSet_Ioc,heightMeasure,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hs,one_div,
    inv_mul_le_iff₀ (by positivity)]
  change (∫ y, F y ∂heightMeasure t) ≤ 4*Real.pi*(rectPotential (2/((5:ℕ):ℝ)) t + tollValue)
  rw [mul_add]
  exact hu

end
end VortexM2.Five
