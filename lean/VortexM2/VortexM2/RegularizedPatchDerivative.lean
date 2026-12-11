import VortexM2.StreamKernelGradientError
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set MeasureTheory Filter
namespace VortexM2
set_option maxHeartbeats 650000

theorem regularizedLog_continuous {ε : ℝ} (he : 0 < ε) : Continuous (regularizedLog ε) :=
  continuous_iff_continuousAt.mpr (fun z => (regularizedLog_hasFDerivAt he z).continuousAt)

theorem regularizedLogDerivative_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (regularizedLogDerivative ε) := by
  have hc : Continuous streamDotCLM := by unfold streamDotCLM; fun_prop
  have hden : Continuous (fun z : ℂ => ‖z‖^2+ε^2) := (continuous_norm.pow 2).add continuous_const
  exact (hden.inv₀ (fun z => (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) (pow_pos he 2)).ne')).smul hc

theorem regularizedLog_integrableOn_of_bounded {D : Set ℂ} (hB : Bornology.IsBounded D)
    {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    IntegrableOn (fun y => regularizedLog ε (z-y)) D := by
  obtain ⟨R,hR⟩ := hB.subset_ball z
  have hc : Continuous fun y => regularizedLog ε (z-y) :=
    (regularizedLog_continuous he).comp (continuous_const.sub continuous_id)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set
    (hR.trans Metric.ball_subset_closedBall)

theorem regularizedPatchLog_hasFDerivAt {D : Set ℂ} (hB : Bornology.IsBounded D)
    {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    HasFDerivAt (fun x : ℂ => ∫ y in D, regularizedLog ε (x-y))
      (∫ y in D, regularizedLogDerivative ε (z-y)) z := by
  have hconst : Integrable (fun _ : ℂ => (2*ε)⁻¹) (volume.restrict D) :=
    integrableOn_const.2 (Or.inr hB.measure_lt_top)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ε := (1:ℝ)) (x₀ := z)
    (F := fun (x y : ℂ) => regularizedLog ε (x-y))
    (F' := fun (x y : ℂ) => regularizedLogDerivative ε (x-y))
    (bound := fun _ => (2*ε)⁻¹) zero_lt_one ?_ (regularizedLog_integrableOn_of_bounded hB he z)
    ?_ ?_ hconst ?_
  · exact Filter.Eventually.of_forall (fun x => ((regularizedLog_continuous he).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · exact ((regularizedLogDerivative_continuous he).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun y x _ => regularizedLogDerivative_norm_le he (x-y))
  · refine ae_of_all _ (fun y x _ => ?_)
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_id] using
      (regularizedLog_hasFDerivAt he (x-y)).comp x ((hasFDerivAt_id x).sub_const y)

theorem regularizedPatchGradient_error {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    ‖(∫ y in D, regularizedLogDerivative ε (z-y)) -
      (∫ y in D, logDerivative (z-y))‖ ≤ Real.pi^2 * ε := by
  have hconst : IntegrableOn (fun _ : ℂ => (2*ε)⁻¹) D :=
    integrableOn_const.2 (Or.inr hB.measure_lt_top)
  have hR : IntegrableOn (fun y => regularizedLogDerivative ε (z-y)) D :=
    hconst.mono' ((regularizedLogDerivative_continuous he).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun y => regularizedLogDerivative_norm_le he (z-y)))
  have hL := logDerivative_integrableOn_of_bounded hD hB z
  have hE : Integrable (fun y => radialKernelError ε (z-y)) (volume : Measure ℂ) :=
    (radialKernelError_integrable he).comp_sub_left z
  rw [← integral_sub hR hL]
  calc
    _ ≤ ∫ y in D, ‖regularizedLogDerivative ε (z-y) - logDerivative (z-y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y in D, radialKernelError ε (z-y) :=
      integral_mono_ae (hR.sub hL).norm hE.integrableOn
        (ae_of_all _ (fun y => regularizedLogDerivative_sub_le he (z-y)))
    _ ≤ ∫ y : ℂ, radialKernelError ε (z-y) :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun y => by unfold radialKernelError; positivity)) hE
    _ = _ := by
      rw [integral_sub_left_eq_self (radialKernelError ε) volume z, radialKernelError_mass he]

#print axioms regularizedPatchLog_hasFDerivAt
#print axioms regularizedPatchGradient_error
end VortexM2
