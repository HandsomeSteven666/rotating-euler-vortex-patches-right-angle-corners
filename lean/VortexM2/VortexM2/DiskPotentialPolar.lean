import VortexM2.PolarIntegralTransfer
import VortexM2.DiskAngularIntegral
import VortexM2.DiskRadialIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
namespace VortexM2

theorem complex_polar_as_unit (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * polarUnit p.2 := by
  rw [Complex.polarCoord_symm_apply]
  congr 1
  unfold polarUnit
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

theorem disk_log_potential_at_real (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hi : IntegrableOn (fun w : ℂ => Real.log ‖(a : ℂ) - w‖)
      (Metric.ball (0 : ℂ) 1)) :
    (∫ w in Metric.ball (0 : ℂ) 1, Real.log ‖(a : ℂ) - w‖) =
      (2 * Real.pi) * ((a ^ 2 - 1) / 4) := by
  let B := Metric.ball (0 : ℂ) 1
  let f : ℂ → ℝ := B.indicator (fun w => Real.log ‖(a : ℂ) - w‖)
  let Q := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let D := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let K : ℝ × ℝ → ℝ := fun p =>
    p.1 * Real.log ‖(a : ℂ) - (p.1 : ℂ) * polarUnit p.2‖
  have hBm : MeasurableSet B := measurableSet_ball
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioo
  have hDm : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hDQ : D ⊆ Q := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hfm : Measurable f := by
    apply Measurable.indicator _ hBm
    exact Real.measurable_log.comp (measurable_const.sub measurable_id).norm
  have hfi : Integrable f := (integrable_indicator_iff hBm).2 hi
  have he : (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) =ᵐ[volume.restrict Q]
      D.indicator K := by
    filter_upwards [ae_restrict_mem hQm] with p hp
    have hp0 : 0 < p.1 := hp.1
    have hmem : Complex.polarCoord.symm p ∈ B ↔ p ∈ D := by
      change dist (Complex.polarCoord.symm p) 0 < 1 ↔ p ∈ D
      rw [dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp0]
      exact ⟨fun h => ⟨⟨hp0, h⟩, hp.2⟩, fun h => h.1.2⟩
    by_cases h : p ∈ D
    · change p.1 * B.indicator (fun w : ℂ => Real.log ‖(a : ℂ) - w‖)
        (Complex.polarCoord.symm p) = D.indicator K p
      rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
      simp only [K, complex_polar_as_unit]
    · change p.1 * B.indicator (fun w : ℂ => Real.log ‖(a : ℂ) - w‖)
        (Complex.polarCoord.symm p) = D.indicator K p
      rw [Set.indicator_of_not_mem (fun hb => h (hmem.1 hb)),
        Set.indicator_of_not_mem h, mul_zero]
  have hiD : IntegrableOn K D := by
    have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) Q :=
      polar_integrable_of_complex hfm hfi
    have hh := (integrable_indicator_iff (μ := volume.restrict Q) hDm).1
      (Integrable.congr hp he)
    simpa only [IntegrableOn, Measure.restrict_restrict hDm, inter_eq_left.mpr hDQ] using hh
  have hF : (∫ p in D, K p) =
      ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (-Real.pi) Real.pi, K (r,s) := by
    exact setIntegral_prod K hiD
  have hAngular :
      (∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (-Real.pi) Real.pi, K (r,s)) =
      ∫ r in Ioo (0 : ℝ) 1, (2 * Real.pi) * (r * Real.log (max a r)) := by
    apply integral_congr_ae
    have hne : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), r ≠ a := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      ae_restrict_of_ae hne] with r hr hra
    simp only [K]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    rw [disk_angular_log_full a r ha hr.1 hra.symm]
    ring
  calc
    (∫ w in B, Real.log ‖(a : ℂ) - w‖) = ∫ w : ℂ, f w := by
      rw [integral_indicator hBm]
    _ = ∫ p in Q, p.1 * f (Complex.polarCoord.symm p) := by
      exact (Complex.integral_comp_polarCoord_symm f).symm
    _ = ∫ p in Q, D.indicator K p := integral_congr_ae he
    _ = ∫ p in D, K p := by
      rw [integral_indicator hDm, Measure.restrict_restrict hDm, inter_eq_left.mpr hDQ]
    _ = (2 * Real.pi) * ((a ^ 2 - 1) / 4) := by
      rw [hF, hAngular, integral_const_mul, ← integral_Ioc_eq_integral_Ioo]
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
        disk_radial_log_max a ha ha1]

#print axioms disk_log_potential_at_real
end VortexM2
