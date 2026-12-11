import VortexM2.CorrectedStreamDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace VortexM2
open Set MeasureTheory Filter Topology

theorem regularizedPatchGradient_continuous {D : Set ℂ} (hB : Bornology.IsBounded D)
    {ε : ℝ} (he : 0 < ε) :
    Continuous (fun z : ℂ => ∫ y in D, regularizedLogDerivative ε (z-y)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ => (2*ε)⁻¹)
  · exact Filter.Eventually.of_forall (fun x => ((regularizedLogDerivative_continuous he).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun x => ae_of_all _ (fun y =>
      regularizedLogDerivative_norm_le he (x-y)))
  · exact integrableOn_const.2 (Or.inr hB.measure_lt_top)
  · refine ae_of_all _ (fun y => ?_)
    exact ((regularizedLogDerivative_continuous he).comp
      (continuous_id.sub continuous_const)).continuousAt

theorem patchLogGradient_continuous {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) :
    Continuous (fun z : ℂ => ∫ y in D, logDerivative (z-y)) := by
  let F := fun n : ℕ => fun z : ℂ => ∫ y in D, regularizedLogDerivative (streamSmoothingScale n) (z-y)
  have hU : TendstoUniformly F (fun z : ℂ => ∫ y in D, logDerivative (z-y)) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    have hf : Tendsto (fun n => Real.pi^2*streamSmoothingScale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using streamSmoothingScale_tendsto.const_mul (Real.pi^2)
    filter_upwards [(tendsto_order.1 hf).2 ε hε] with n hn z
    rw [dist_comm, dist_eq_norm]
    exact (regularizedPatchGradient_error hD hB (streamSmoothingScale_pos n) z).trans_lt hn
  exact hU.continuous (Filter.Eventually.of_forall (fun n =>
    regularizedPatchGradient_continuous hB (streamSmoothingScale_pos n)))

theorem correctedPatchStream_contDiff_one {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) : ContDiff ℝ 1 (correctedPatchStream G) := by
  apply contDiff_one_iff_fderiv.2
  refine ⟨fun z => (correctedPatchStream_hasFDerivAt hG hB z).differentiableAt,?_⟩
  have heq : fderiv ℝ (correctedPatchStream G) = correctedPatchDerivative G :=
    funext (fun z => (correctedPatchStream_hasFDerivAt hG hB z).fderiv)
  rw [heq]
  have hs : Continuous streamDotCLM := by unfold streamDotCLM; fun_prop
  exact ((patchLogGradient_continuous (patch_isOpen hG).measurableSet hB).const_smul
    (1/(2*Real.pi))).sub (hs.const_smul (angularVelocity G))

#print axioms correctedPatchStream_contDiff_one
end VortexM2
