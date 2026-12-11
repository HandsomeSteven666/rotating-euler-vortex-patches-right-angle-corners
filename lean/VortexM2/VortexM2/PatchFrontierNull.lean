import VortexM2.DiskPotentialPolar
import VortexM2.WeakEulerMeasurable

open Set MeasureTheory Filter
namespace VortexM2

theorem patch_frontier_volume_zero {G : ℝ → ℝ} (hG : Continuous G) :
    (volume : Measure ℂ) (frontier (patch G)) = 0 := by
  let D := frontier (patch G)
  let Q := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let F : ℂ → ENNReal := D.indicator (fun _ => 1)
  let R := fun θ : ℝ => Real.exp (-(G (phase (polarUnit θ)))/2)
  have hD : MeasurableSet D := isClosed_frontier.measurableSet
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioo
  have hR : Continuous R :=
    Real.continuous_exp.comp ((hG.comp (phase_continuous.comp polarUnit_continuous)).neg.div_const 2)
  have hAE : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.1 ≠ R p.2 := by
    have hp : MeasurableSet {p : ℝ × ℝ | p.1 ≠ R p.2} :=
      (measurableSet_eq_fun measurable_fst (hR.measurable.comp measurable_snd)).compl
    apply (Measure.ae_prod_iff_ae_ae hp).2
    apply (Measure.ae_ae_comm (p := fun r θ : ℝ => r ≠ R θ) hp).2
    exact ae_of_all _ (fun θ => by
      rw [ae_iff]
      simp)
  have hpQ : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ×ℝ)), p.1 ≠ R p.2 := hAE
  have hzero : ∀ᵐ p ∂(volume : Measure (ℝ×ℝ)).restrict Q,
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) = 0 := by
    filter_upwards [ae_restrict_mem hQ, ae_restrict_of_ae hpQ] with p hp hne
    have hmem : Complex.polarCoord.symm p ∉ D := by
      intro hh
      unfold D at hh
      rw [patch_frontier_eq hG] at hh
      change ‖Complex.polarCoord.symm p‖ = patchRadius G (Complex.polarCoord.symm p) at hh
      have hp0 : 0 < p.1 := hp.1
      rw [complex_polar_as_unit, patchRadius, direction_positive_mul hp0,
        direction_unit (polarUnit_norm _), norm_mul, polarUnit_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0] at hh
      exact hne hh
    change ENNReal.ofReal p.1 • D.indicator (fun _ : ℂ => (1 : ENNReal))
      (Complex.polarCoord.symm p) = 0
    rw [indicator_of_not_mem hmem, smul_zero]
  calc
    (volume : Measure ℂ) D = ∫⁻ w : ℂ, F w := by
      rw [lintegral_indicator hD]
      simp
    _ = ∫⁻ p in Q, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) :=
      (Complex.lintegral_comp_polarCoord_symm F).symm
    _ = 0 := by rw [lintegral_congr_ae hzero, lintegral_zero]

#print axioms patch_frontier_volume_zero
end VortexM2
