import VortexM2.RegularizedStreamKernel
import VortexM2.RegularizedKernelMass

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 600000

noncomputable def logDerivative (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (‖z‖^2)⁻¹ • streamDotCLM z

theorem logDerivative_norm_le (z : ℂ) : ‖logDerivative z‖ ≤ ‖z‖⁻¹ := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg _
  have h := norm_smul_le ((‖z‖^2)⁻¹) (streamDotCLM z)
  calc
    ‖logDerivative z‖ ≤ (‖z‖^2)⁻¹*‖streamDotCLM z‖ := by
      have hpos : 0 ≤ (‖z‖^2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      simpa only [logDerivative, Real.norm_eq_abs, abs_of_nonneg hpos] using h
    _ ≤ (‖z‖^2)⁻¹*‖z‖ :=
      mul_le_mul_of_nonneg_left (streamDotCLM_norm_le z) (inv_nonneg.2 (sq_nonneg _))
    _ = ‖z‖⁻¹ := by
      by_cases hz : ‖z‖=0
      · simp [hz]
      · field_simp [hz]
        ring

theorem regularizedLogDerivative_sub_le {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    ‖regularizedLogDerivative ε z - logDerivative z‖ ≤ radialKernelError ε z := by
  by_cases hz : z = 0
  · subst z
    simp [regularizedLogDerivative,logDerivative,streamDotCLM,radialKernelError]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖^2 := pow_pos hr 2
  have hp : 0 < ‖z‖^2+ε^2 := add_pos_of_pos_of_nonneg hsq (sq_nonneg _)
  have hsc : (‖z‖^2+ε^2)⁻¹-(‖z‖^2)⁻¹ =
      -(ε^2/((‖z‖^2)*(‖z‖^2+ε^2))) := by
    field_simp [hp.ne',hsq.ne']
    ring
  have hnon : 0 ≤ ε^2/((‖z‖^2)*(‖z‖^2+ε^2)) := by positivity
  rw [regularizedLogDerivative,logDerivative,← sub_smul,hsc]
  have hb := norm_smul_le (-(ε^2/((‖z‖^2)*(‖z‖^2+ε^2)))) (streamDotCLM z)
  rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg hnon] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (streamDotCLM_norm_le z) hnon).trans_eq ?_)
  unfold radialKernelError
  field_simp [hr.ne',hp.ne']
  ring

theorem logDerivative_measurable : Measurable logDerivative := by
  have hCLM : Continuous streamDotCLM := by
    unfold streamDotCLM
    fun_prop
  exact ((continuous_norm.pow 2).measurable.inv).smul hCLM.measurable

theorem logDerivative_integrableOn_of_bounded {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (z : ℂ) :
    IntegrableOn (fun y => logDerivative (z-y)) D := by
  obtain ⟨R,hR⟩ := hB.subset_ball z
  have hi : Integrable (fun y => Real.exp (R^2)*gaussianInverseRadius (z-y))
      (volume : Measure ℂ) :=
    (gaussianInverseRadius_integrable.comp_sub_left z).const_mul _
  have hm : Measurable (fun y : ℂ => logDerivative (z-y)) :=
    logDerivative_measurable.comp (measurable_const.sub measurable_id)
  apply hi.integrableOn.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) hD] with y hy
  have hnorm : ‖z-y‖<R := by
    have hh := hR hy
    rwa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hh
  have hsq := pow_le_pow_left₀ (norm_nonneg (z-y)) hnorm.le 2
  have he : 1 ≤ Real.exp (R^2)*Real.exp (-‖z-y‖^2) := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  apply (logDerivative_norm_le (z-y)).trans
  unfold gaussianInverseRadius
  rw [show Real.exp (R^2)*(‖z-y‖⁻¹*Real.exp (-‖z-y‖^2)) =
    (‖z-y‖⁻¹)*(Real.exp (R^2)*Real.exp (-‖z-y‖^2)) by ring]
  exact le_mul_of_one_le_right (by positivity) he

#print axioms regularizedLogDerivative_sub_le
#print axioms logDerivative_integrableOn_of_bounded
end VortexM2
