import VortexM2.SixPoint

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Probe (tax tax_cont tax_int)

theorem miss {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (ht : CostOK t c) (hy : 0 < y) (hne : t ≠ y) :
    -(∫ s in (0:ℝ)..r, kernelW Real.pi t s y) ≤
      if y ≤ 1 then 4*width*(c+1-y) else 0 := by
  let f (s : ℝ) := kernelW Real.pi t s y
  have hi : Continuous f := kernelW_angle_continuous _ _ _ hy hne
  have hw : 0 < width := by unfold width; positivity
  split
  · rename_i h
    let a := min r width
    have ha : 0 ≤ a := le_min hr.1 hw.le
    have har : a ≤ r := min_le_left _ _
    have haw : a ≤ width := min_le_right _ _
    have he : 0 ≤ ∫ s in a..r, f s := by
      rcases le_total r width with h|h
      · simp [a,min_eq_left h]
      have he : a = width := min_eq_right h
      apply intervalIntegral.integral_nonneg har
      exact fun s hs => positive_region ht.1 hy hne ⟨ha.trans hs.1,hs.2.trans hr.2⟩
        (Or.inl (he.symm.trans_le hs.1))
    have i := (tax_cont c hy).intervalIntegrable (μ := volume)
    have hb := intervalIntegral.integral_mono_on ha
      (hi.neg.intervalIntegrable _ _) (i _ _) (fun x hx => tax_point ht ⟨hy,h⟩
        ⟨hx.1,hx.2.trans haw⟩)
    have hu : 0 ≤ ∫ s in a..width, tax c y s :=
      intervalIntegral.integral_nonneg haw (fun _ hx => tax_pos ht ⟨hy,h⟩ hx.2)
    have hv := tax_int c ⟨hy,h⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (i _ a) (i _ _)] at hv
    rw [intervalIntegral.integral_neg] at hb
    change -(∫ s in (0:ℝ)..r, f s) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ a)
      (hi.intervalIntegrable a _)]
    linarith only [hb,hu,hv,he]
  · rename_i h
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hr.1
      (fun s hs => positive_region ht.1 hy hne ⟨hs.1,hs.2.trans hr.2⟩ (Or.inr (lt_of_not_ge h).le)))

def toll (c : ℝ) := (Ioc (0:ℝ) 1).indicator (fun y => 4*width*(c+1-y))
def tollValue (c : ℝ) := 3/8*(c+1/2)

theorem at_layer (m : ℕ) (hg : Monotone G) (ht : CostOK t c) (hy : y ∈ Ioc 0 t)
    (hne : t ≠ y) :
    layer m G t Real.pi y ≤ 4*Real.pi*(weight m y*y) + toll c y := by
  obtain ⟨r,hr,he⟩ := layer_eq m hg t y
  have hc := kernelW_angle_continuous Real.pi t y hy.1 hne
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r Real.pi)
  rw [kernelW_angle_mean _ _ _ hy.1 hne,min_eq_right hy.2] at h
  have hh := miss hr ht hy.1 hne
  have heq : toll c y = if y ≤ 1 then 4*width*(c+1-y) else 0 := by
    simp only [toll,Set.indicator,mem_Ioc,hy.1,true_and]
  rw [← heq] at hh
  have hp : 0 ≤ toll c y := by
    rw [heq]
    split
    · rename_i hy1
      exact mul_nonneg (by unfold width; positivity)
        (by linarith [ht.2.1])
    · exact le_rfl
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ weight m y from (Real.exp_pos _).le)
  rw [he,tail]
  linarith [congrArg (fun z => weight m y*z) h, mul_le_mul_of_nonneg_right (weight_le m hy.1.le) hp]

theorem fee (ht : CostOK t c) : Integrable (toll c) (heightMeasure t) ∧
    (∫ y, toll c y ∂heightMeasure t) = 4*Real.pi*tollValue c := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc_right (a := (0:ℝ)) (show 1 ≤ t by linarith [ht.1]))
  have hc : Continuous (fun y => 4*width*(c+1-y)) := by fun_prop
  unfold toll heightMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,Measure.restrict_restrict
      measurableSet_Ioc,he]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable _ _)
  · rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
      ← intervalIntegral.integral_of_le zero_le_one]
    unfold tollValue width
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring

theorem top_potential (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (ht : CostOK (G Real.pi) c) :
    potential m G Real.pi (G Real.pi) ≤ rectPotential (2/m) (G Real.pi) + tollValue c := by
  let t := G Real.pi
  have hpos : 0 ≤ t := by unfold t; linarith [ht.1]
  have hM : t ≤ M := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  obtain ⟨hi,he⟩ := layer_integral m w hg hpos (right_mem_Icc.mpr Real.pi_pos.le)
  let F := layer m G t Real.pi
  have hz : F =ᵐ[heightMeasure M] (Ioc 0 t).indicator F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
      measurableSet_Ioc] with y hy
    by_cases h : y ∈ Ioc 0 t
    · rw [indicator_of_mem h]
    rw [indicator_of_not_mem h]
    change (∫ s, slice m G t Real.pi (s,y) ∂Sector.μ) = 0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Real.pi)
      measurableSet_Ioc] with s hs
    have h' : (s,y) ∉ heightSubgraph G := fun u => h ⟨hy.1,le_trans u (hg.2 hs.2)⟩
    simp only [slice,indicator_of_not_mem h',Pi.zero_apply]
  have hs : Ioc (0:ℝ) t ⊆ Ioc 0 M := Ioc_subset_Ioc_right hM
  have hi' : Integrable F (heightMeasure t) := IntegrableOn.mono_set hi hs
  have hc : Integrable (fun y => weight m y*y) (heightMeasure t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpos).mp
      (((weight_cont m).mul continuous_id').intervalIntegrable _ _)
  have hne : ∀ᵐ y ∂heightMeasure t, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have ha : F ≤ᵐ[heightMeasure t] fun y => 4*Real.pi*(weight m y*y) + toll c y := by
    filter_upwards [hne,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 t)
      measurableSet_Ioc] with y hne hy
    exact at_layer m hg.2 ht hy hne.symm
  have hq := fee ht
  have hu := integral_mono_ae hi' ((hc.const_mul (4*Real.pi)).add hq.1) ha
  simp only [Pi.add_apply] at hu
  rw [integral_add (hc.const_mul (4*Real.pi)) hq.1,integral_const_mul,rect_total hm hpos,hq.2] at hu
  rw [he,integral_congr_ae hz,integral_indicator measurableSet_Ioc,heightMeasure,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hs,one_div,
    inv_mul_le_iff₀ (by positivity)]
  change (∫ y, F y ∂heightMeasure t) ≤ 4*Real.pi*(rectPotential (2/m) t + tollValue c)
  rw [mul_add]
  exact hu

end
end VortexM2.Six
