import VortexM2.PoissonMean

open MeasureTheory Set Filter
namespace VortexM2

theorem kernelU_angle_continuous {y : ℝ} (hy : 0 < y) :
    Continuous (fun s => kernelU s y) := by
  have hN : Continuous (fun s => kernelN s y) := continuous_const.sub Real.continuous_cos
  have hn (s : ℝ) : kernelN s y ≠ 0 := by
    unfold kernelN
    exact ((Real.one_lt_cosh.mpr hy.ne').trans_le' (Real.cos_le_one s) |> sub_pos.mpr).ne'
  exact continuous_const.add (continuous_const.div hN hn)

theorem kernelU_height_nonneg {s y : ℝ} (hy : 0 < y) : 0 ≤ kernelU s y := by
  unfold kernelU kernelN
  have hp : 0 < Real.cosh y - Real.cos s :=
    sub_pos.mpr ((Real.cos_le_one s).trans_lt (Real.one_lt_cosh.mpr hy.ne'))
  exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy.le) hp.le)

theorem angular_integrand_rectangle_integrable {M : ℝ} :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.2)*kernelU p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod ((volume : Measure ℝ).restrict (Ioc 0 M))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) M)
  let f : ℝ → ℝ → ℝ := fun s y => Real.exp (-y)*kernelU s y
  have hm : Measurable (Function.uncurry f) := by
    exact ((Real.continuous_exp.measurable.comp measurable_snd.neg).mul
      (measurable_const.add ((Real.continuous_sinh.measurable.comp measurable_snd).div
        ((Real.continuous_cosh.measurable.comp measurable_snd).sub
         (Real.continuous_cos.measurable.comp measurable_fst)))))
  have hY := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) M) measurableSet_Ioc
  have hSlice {y : ℝ} (hy : 0 < y) : (∫ s, f s y ∂μ) = Real.exp (-y)*(2*Real.pi) := by
    dsimp [μ]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, kernelU_half_mean hy]
  have hE : (fun y => ∫ s, ‖f s y‖ ∂μ) =ᵐ[ν] (fun y => Real.exp (-y)*(2*Real.pi)) := by
    filter_upwards [hY] with y hy
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (kernelU_height_nonneg hy.1))]
    exact hSlice hy.1
  have hC : Continuous (fun y : ℝ => Real.exp (-y)*(2*Real.pi)) :=
    (Real.continuous_exp.comp continuous_neg).mul continuous_const
  change Integrable (Function.uncurry f) (μ.prod ν)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hY] with y hy
    have hc : Continuous (fun s => f s y) := continuous_const.mul (kernelU_angle_continuous hy.1)
    exact (hc.intervalIntegrable (μ := volume) 0 Real.pi).1
  · exact (((hC.intervalIntegrable (μ := volume) 0 M).1).congr hE.symm)

theorem angular_rectangle_aux {M : ℝ} (hM : 0 ≤ M) :
    (IntervalIntegrable (fun s : ℝ => ∫ y in (0 : ℝ)..M,
      Real.exp (-y)*kernelU s y) volume 0 Real.pi) ∧
    ((∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..M,
      Real.exp (-y)*kernelU s y) = 2*Real.pi*(1-Real.exp (-M))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) M)
  let f : ℝ → ℝ → ℝ := fun s y => Real.exp (-y)*kernelU s y
  have hY := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) M) measurableSet_Ioc
  have hSlice {y : ℝ} (hy : 0 < y) : (∫ s, f s y ∂μ) = Real.exp (-y)*(2*Real.pi) := by
    dsimp [μ]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, kernelU_half_mean hy]
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := angular_integrand_rectangle_integrable
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le hM]
    exact hi.integral_prod_left
  simp_rw [intervalIntegral.integral_of_le hM, intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ s, ∫ y, f s y ∂ν ∂μ) = _
  rw [integral_integral_swap hi]
  have ha : (fun y => ∫ s, f s y ∂μ) =ᵐ[ν] (fun y => Real.exp (-y)*(2*Real.pi)) := by
    filter_upwards [hY] with y hy
    exact hSlice hy.1
  rw [integral_congr_ae ha]
  dsimp [ν]
  rw [← intervalIntegral.integral_of_le hM, intervalIntegral.integral_mul_const]
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x := by
    simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp
  ring


theorem angular_moment_le_cap {G : ℝ → ℝ} {κ M : ℝ}
    (hG : Measurable G) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (h0 : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G s)
    (hcone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ κ*s)
    (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ M) :
    angularMoment G ≤ 1 - Real.exp (-M) := by
  let f : ℝ → ℝ → ℝ := fun s y => Real.exp (-y)*kernelU s y
  have ho := angular_outer_integrable hG hκ h0 hcone
  have hp : ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      (∫ y in (0 : ℝ)..G s, f s y) ≤ ∫ y in (0 : ℝ)..M, f s y := by
    intro s hs
    have hi := angular_inner_integrable (b := M) hs.1 hs.2
    apply intervalIntegral.integral_mono_interval (le_refl _) (h0 s hs) (hcap s hs) ?_ hi
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) M) measurableSet_Ioc] with y hy
    exact mul_nonneg (Real.exp_pos _).le (kernelU_height_nonneg hy.1)
  have hrect := angular_rectangle_aux hM
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le ho hrect.1
    (fun s hs => hp s ⟨hs.1, hs.2.le⟩)
  unfold angularMoment
  have hπ : 0 < 2*Real.pi := by positivity
  have hR := mul_le_mul_of_nonneg_left hh (one_div_nonneg.mpr hπ.le)
  rw [hrect.2] at hR
  have hli : 1 / (2 * Real.pi) * (2 * Real.pi * (1 - Real.exp (-M))) =
      1 - Real.exp (-M) := by field_simp [hπ.ne']
  exact hR.trans_eq hli

theorem angularVelocity_of_bounded_cone {G : ℝ → ℝ} {κ M : ℝ}
    (hG : Measurable G) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hpos : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 < G s)
    (hcone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ κ*s)
    (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ M) :
    0 < angularVelocity G ∧ angularVelocity G < 1/2 := by
  apply angularVelocity_in_range (angular_moment_positive hG hκ hpos hcone)
  exact (angular_moment_le_cap hG hκ hM (fun s hs => (hpos s hs).le) hcone hcap).trans_lt
    (by linarith [Real.exp_pos (-M)])


end VortexM2
#print axioms VortexM2.angular_rectangle_aux
#print axioms VortexM2.angularVelocity_of_bounded_cone
