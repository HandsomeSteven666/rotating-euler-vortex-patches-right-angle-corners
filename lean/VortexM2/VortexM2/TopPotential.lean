import VortexM2.TopRectangle
import VortexM2.TargetBIntegrableAndTails

/-! The rectangle estimate for the actual potential, with no hypothesis
on a vertical comparison integral. The exceptional height y = t has measure zero. -/
open Set MeasureTheory
namespace VortexM2.Band
open Sector
noncomputable section

variable {m : ℕ} {G L U : ℝ → ℝ} {M κ t y : ℝ}

def charge := (Ioc (0:ℝ) 1).indicator (fun y => width*debt y)

theorem layer_top (m : ℕ) (hg : Monotone G) (ht : 3 ≤ t) (hy : y ∈ Ioc 0 t)
    (hne : t ≠ y) :
    layer m G t Real.pi y ≤ 4*Real.pi*(weight m y*y) + charge y := by
  obtain ⟨r,hr,he⟩ := layer_eq m hg t y
  have hc := kernelW_angle_continuous Real.pi t y hy.1 hne
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r Real.pi)
  rw [kernelW_angle_mean _ _ _ hy.1 hne,min_eq_right hy.2] at h
  have hh := miss_bound hr ht hy.1 hne
  have heq : charge y = if y ≤ 1 then width*debt y else 0 := by
    simp only [charge,Set.indicator,mem_Ioc,hy.1,true_and]
  rw [← heq] at hh
  have hp : 0 ≤ charge y := by
    rw [heq]
    split
    · rename_i hy1
      exact mul_nonneg (by unfold width; positivity)
        (by unfold debt; linarith [Real.log_nonpos hy.1.le hy1])
    · exact le_rfl
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ weight m y from (Real.exp_pos _).le)
  rw [he,tail]
  linarith [congrArg (fun z => weight m y*z) h, mul_le_mul_of_nonneg_right (weight_le m hy.1.le) hp]

theorem charge_total (ht : 3 ≤ t) : Integrable charge (heightMeasure t) ∧
    (∫ y, charge y ∂heightMeasure t) = 4*Real.pi*(7/16) := by
  have hi := intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 1)
  have he := inter_eq_left.mpr (Ioc_subset_Ioc_right (a := (0:ℝ)) (show 1 ≤ t by linarith))
  unfold charge heightMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,Measure.restrict_restrict
      measurableSet_Ioc,he]
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact (((continuous_const.intervalIntegrable _ _).sub hi).const_mul _).const_mul _
  · rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
      ← intervalIntegral.integral_of_le zero_le_one]
    unfold debt width
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi,integral_log,
      intervalIntegral.integral_const,smul_eq_mul,Real.log_one]
    ring

theorem rect_total (hm : 1 ≤ m) (ht : 0 ≤ t) :
    (∫ y, weight m y*y ∂heightMeasure t) = rectPotential (2/m) t := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let b := 2/(m:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hd (x : ℝ) : HasDerivAt (rectPotential b) (weight m x*x) x := by
    have hl := ((hasDerivAt_id' x).const_mul b).const_add (1:ℝ)
    convert ((hl.mul (dw m x)).const_sub (1:ℝ)).div_const (b^2) using 1
    change weight m x*x = -(b*1*weight m x + (1+b*x)*(-b*weight m x))/b^2
    field_simp
    ring
  rw [heightMeasure,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (((weight_cont m).mul continuous_id').intervalIntegrable _ _)]
  simp [rectPotential,b]

theorem top_bound (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (ht : 3 ≤ G Real.pi) :
    potential m G Real.pi (G Real.pi) ≤ rectPotential (2/m) (G Real.pi) + 7/16 := by
  let t := G Real.pi
  have hpos : 0 ≤ t := by unfold t; linarith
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
  have ha : F ≤ᵐ[heightMeasure t] fun y => 4*Real.pi*(weight m y*y) + charge y := by
    filter_upwards [hne,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 t)
      measurableSet_Ioc] with y hne hy
    exact layer_top m hg.2 ht hy hne.symm
  have hq := charge_total ht
  have hu := integral_mono_ae hi' ((hc.const_mul (4*Real.pi)).add hq.1) ha
  simp only [Pi.add_apply] at hu
  rw [integral_add (hc.const_mul (4*Real.pi)) hq.1,integral_const_mul,rect_total hm hpos,hq.2] at hu
  rw [he,integral_congr_ae hz,integral_indicator measurableSet_Ioc,heightMeasure,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hs,one_div,
    inv_mul_le_iff₀ (by positivity)]
  change (∫ y, F y ∂heightMeasure t) ≤ 4*Real.pi*(rectPotential (2/m) t + 7/16)
  rw [mul_add]
  exact hu

#print axioms top_bound
end
end VortexM2.Band
