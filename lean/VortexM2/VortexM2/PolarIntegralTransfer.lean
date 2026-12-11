import Mathlib.Analysis.SpecialFunctions.PolarCoord

open Set MeasureTheory
namespace VortexM2

theorem polar_integrable_of_complex {f : ℂ → ℝ} (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
      (_root_.polarCoord.target) := by
  have hp : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have he : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [he]
    fun_prop
  constructor
  · exact (measurable_fst.mul (hm.comp hp)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_norm]
    have h := (hasFiniteIntegral_iff_norm (μ := volume) f).1 hi.2
    rw [← Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)] at h
    refine lt_of_eq_of_lt ?_ h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem _root_.polarCoord.open_target.measurableSet] with p hp
    have hp0 : 0 ≤ p.1 := hp.1.le
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp0, ENNReal.ofReal_mul hp0]
    rfl

#print axioms polar_integrable_of_complex
end VortexM2
