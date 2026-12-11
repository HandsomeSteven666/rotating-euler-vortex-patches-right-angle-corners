import VortexM2.BiotSavartIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set MeasureTheory
namespace VortexM2

theorem log_norm_integrableOn_of_bounded {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (z : ℂ) :
    IntegrableOn (fun y => Real.log ‖z-y‖) D := by
  obtain ⟨R,hR⟩ := hB.subset_ball z
  have hI : Integrable (fun y => Real.exp (R^2) * gaussianInverseRadius (z-y))
      (volume : Measure ℂ) :=
    (gaussianInverseRadius_integrable.comp_sub_left z).const_mul _
  have hC : IntegrableOn (fun _ : ℂ => R) D :=
    integrableOn_const.2 (Or.inr hB.measure_lt_top)
  have hm : Measurable (fun y : ℂ => Real.log ‖z-y‖) :=
    Real.measurable_log.comp (measurable_const.sub measurable_id).norm
  apply (hC.add hI.integrableOn).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) hD] with y hy
  have hnorm : ‖z-y‖<R := by
    have hh := hR hy
    rwa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hh
  have hRpos : 0 < R := (norm_nonneg _).trans_lt hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg (z-y)) hnorm.le 2
  have he : 1 ≤ Real.exp (R^2) * Real.exp (-‖z-y‖^2) := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hh : ‖z-y‖⁻¹ ≤ Real.exp (R^2) * gaussianInverseRadius (z-y) := by
    unfold gaussianInverseRadius
    rw [show Real.exp (R^2) * (‖z-y‖⁻¹ * Real.exp (-‖z-y‖^2)) =
        ‖z-y‖⁻¹ * (Real.exp (R^2) * Real.exp (-‖z-y‖^2)) by ring]
    exact le_mul_of_one_le_right (by positivity) he
  have hab : |Real.log ‖z-y‖| ≤ R + ‖z-y‖⁻¹ := by
    by_cases h0 : ‖z-y‖ = 0
    · rw [h0]; simpa using hRpos.le
    have hp : 0 < ‖z-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    by_cases h1 : ‖z-y‖ ≤ 1
    · rw [abs_of_nonpos (Real.log_nonpos hp.le h1), ← Real.log_inv]
      have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (le_of_lt (lt_of_not_ge h1)))]
      have hl := Real.log_le_sub_one_of_pos hp
      have hInv : 0 ≤ ‖z-y‖⁻¹ := inv_nonneg.2 hp.le
      linarith
  exact hab.trans (add_le_add_left hh R)

#print axioms log_norm_integrableOn_of_bounded
end VortexM2
