import VortexM2.MfoldReduction
import VortexM2.AngularSpeed

open Set MeasureTheory
namespace VortexM2.Sector
noncomputable section
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

theorem weight_cont (m : ℕ) : Continuous (weight m) := by unfold weight; fun_prop

theorem weight_integral (hm : 1 ≤ m) (M : ℝ) :
    (∫ y in (0:ℝ)..M, weight m y) = height m M := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hd (x : ℝ) : HasDerivAt (height m) (weight m x) x := by
    have he := (((hasDerivAt_id' x).const_mul (-(2/(m:ℝ)))).exp.const_sub (1:ℝ)).div_const (2/(m:ℝ))
    convert he using 1
    unfold weight
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((weight_cont m).intervalIntegrable _ _)]
  simp [height,weight]

theorem uint_rectangle (m : ℕ) (M : ℝ) :
    Integrable (fun p : ℝ × ℝ => weight m p.2 * kernelU p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod ((volume : Measure ℝ).restrict (Ioc 0 M))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) M)
  let f (s y : ℝ) := weight m y * kernelU s y
  have hY := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) M) measurableSet_Ioc
  have hme : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f kernelU kernelN weight
    fun_prop
  change Integrable (Function.uncurry f) (μ.prod ν)
  apply (integrable_prod_iff' hme.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hY] with y hy
    have hc : Continuous (fun s => f s y) := continuous_const.mul (kernelU_angle_continuous hy.1)
    exact (hc.intervalIntegrable (μ := volume) 0 Real.pi).1
  · have hc : Continuous (fun y => weight m y * (2*Real.pi)) := (weight_cont m).mul continuous_const
    refine ((hc.intervalIntegrable (μ := volume) 0 M).1).congr ?_
    filter_upwards [hY] with y hy
    simp only [Function.uncurry,f,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (show 0 ≤ weight m y from (Real.exp_pos _).le) (kernelU_height_nonneg hy.1))]
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const_mul,
      kernelU_half_mean hy.1]

theorem flux_bounds (hm : 1 ≤ m) (hG : Measurable G)
    (hp : ∀ s, 0 < s → s ≤ Real.pi → 0 < G s)
    (hc : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ M) : 0 < flux m G ∧ flux m G ≤ height m M := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) M)
  let f (s y : ℝ) := weight m y * kernelU s y
  let K := {p : ℝ × ℝ | p.2 ≤ G p.1}
  have hK : MeasurableSet K := measurableSet_le measurable_snd (hG.comp measurable_fst)
  have hp' (s : ℝ) (hs : s ∈ Ioc (0:ℝ) Real.pi) : 0 ≤ G s := (hp s hs.1 hs.2).le
  have hM := (hp' _ (right_mem_Ioc.mpr Real.pi_pos)).trans (hc _ (right_mem_Ioc.mpr Real.pi_pos))
  have hI : Integrable (Function.uncurry f) (μ.prod ν) := uint_rectangle m M
  have hJ := hI.indicator hK
  have hi : IntervalIntegrable (fun s => ∫ y in (0:ℝ)..G s, f s y) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    refine hJ.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc] with s hs
    have he : Iic (G s) ∩ Ioc 0 M = Ioc 0 (G s) := by
      ext y
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      exact ⟨fun ⟨h,l,_⟩ => ⟨l,h⟩,fun ⟨l,h⟩ => ⟨h,l,h.trans (hc s hs)⟩⟩
    change (∫ y, (Iic (G s)).indicator (f s) y ∂ν) = _
    rw [integral_indicator measurableSet_Iic, intervalIntegral.integral_of_le (hp' s hs)]
    dsimp only [ν]
    rw [Measure.restrict_restrict measurableSet_Iic,he]
  have hin (s : ℝ) (hs : s ∈ Ioo (0:ℝ) Real.pi) : Continuous (f s) := by
    have hne (y : ℝ) : kernelN s y ≠ 0 := ne_of_gt
      ((show 0 < 2/Real.pi^2*s^2 from by have := hs.1; positivity).trans_le
        (kernelN_angular_minorant (y := y) (by rw [abs_of_pos hs.1]; exact hs.2.le)))
    exact (weight_cont m).mul (continuous_const.add (Real.continuous_sinh.div
      (Real.continuous_cosh.sub continuous_const) hne))
  unfold flux
  constructor
  · apply mul_pos (by positivity)
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ Real.pi_pos
    intro s hs
    apply intervalIntegral.intervalIntegral_pos_of_pos_on ((hin s hs).intervalIntegrable _ _)
      _ (hp s hs.1 hs.2.le)
    intro y hy
    exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1.le)
        (kernelN_pos_of_height_ne_zero s hy.1.ne').le))
  · have hrect : IntervalIntegrable (fun s => ∫ y in (0:ℝ)..M, f s y) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      simp_rw [intervalIntegral.integral_of_le hM]
      exact hI.integral_prod_left
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hi hrect (by
      intro s hs
      have hs' := (show s ∈ Ioc 0 Real.pi from ⟨hs.1,hs.2.le⟩)
      apply intervalIntegral.integral_mono_interval le_rfl (hp' s hs') (hc s hs') _
        ((hin s hs).intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Ioc (0:ℝ) M) measurableSet_Ioc] with y hy
      exact mul_nonneg (Real.exp_pos _).le (kernelU_height_nonneg hy.1))
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1/(2*Real.pi))).trans_eq ?_
    simp_rw [intervalIntegral.integral_of_le hM,intervalIntegral.integral_of_le Real.pi_pos.le]
    change 1/(2*Real.pi) * (∫ s, ∫ y, f s y ∂ν ∂μ) = _
    rw [integral_integral_swap hI]
    have he : (fun y => ∫ s, f s y ∂μ) =ᵐ[ν] fun y => weight m y * (2*Real.pi) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Ioc (0:ℝ) M) measurableSet_Ioc] with y hy
      dsimp only [μ,f]
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const_mul,
        kernelU_half_mean hy.1]
    rw [integral_congr_ae he]
    dsimp only [ν]
    rw [← intervalIntegral.integral_of_le hM,intervalIntegral.integral_mul_const,weight_integral hm]
    field_simp [Real.pi_ne_zero]

theorem flux_range (hm : 1 ≤ m) (hG : Continuous G)
    (hp : ∀ s, 0 < s → s ≤ Real.pi → 0 < G s) : 0 < flux m G ∧ flux m G < (m:ℝ)/2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).bddAbove_image hG.continuousOn
  obtain ⟨ha,hb⟩ := flux_bounds hm hG.measurable hp
    (M := M) (fun s hs => hM (mem_image_of_mem G ⟨hs.1.le,hs.2⟩))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨ha,hb.trans_lt ?_⟩
  rw [height,div_lt_iff₀ (by positivity),show (m:ℝ)/2 * (2/m) = 1 by field_simp]
  exact sub_lt_self _ (Real.exp_pos _)

theorem speed_range (hm : 1 ≤ m) (hG : Continuous G)
    (hp : ∀ s, 0 < s → s ≤ Real.pi → 0 < G s) :
    0 < speed m G ∧ speed m G < 1/2 := by
  obtain ⟨ha,hb⟩ := flux_range hm hG hp
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hm0).mpr (by linarith)),sub_lt_self _ (div_pos ha hm0)⟩

#print axioms flux_bounds
#print axioms speed_range
end
end VortexM2.Sector
