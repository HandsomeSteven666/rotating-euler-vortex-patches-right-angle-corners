import VortexM2.WeakEulerMeasurable
import VortexM2.DiskPotential

open Set MeasureTheory
namespace VortexM2

theorem rotatingSet_measurable {D : Set ℂ} (hD : MeasurableSet D) (Ω t : ℝ) :
    MeasurableSet (rotatingSet D Ω t) := by
  rw [rotatingSet_preimage]
  exact hD.preimage (measurable_const.mul measurable_id)

theorem rotated_indicator_comp {E : Type*} [Zero E] (D : Set ℂ) (Ω t : ℝ) (f : ℂ → E) :
    (fun w => (rotatingSet D Ω t).indicator f (polarUnit (Ω*t)*w)) =
    D.indicator (fun w => f (polarUnit (Ω*t)*w)) := by
  funext w
  have h (w : ℂ) : polarUnit (Ω*t)*w ∈ rotatingSet D Ω t ↔ w ∈ D := by
    rw [rotatingSet_preimage]
    change ((polarUnit (Ω*t))⁻¹*(polarUnit (Ω*t)*w))∈D ↔ w∈D
    rw [← mul_assoc, inv_mul_cancel₀ (polarUnit_nonzero _), one_mul]
  by_cases hw : w ∈ D
  · rw [indicator_of_mem ((h w).2 hw), indicator_of_mem hw]
  · rw [indicator_of_not_mem (fun h' => hw ((h w).1 h')), indicator_of_not_mem hw]

theorem integral_rotatingSet_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℂ} (hD : MeasurableSet D) (Ω t : ℝ) (f : ℂ → E) :
    (∫ w in rotatingSet D Ω t, f w) = ∫ w in D, f (polarUnit (Ω*t)*w) := by
  let a := polarUnit (Ω*t)
  let e := unitComplexRotation a (polarUnit_norm _)
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    ((rotatingSet D Ω t).indicator f)
  have he : (fun w => (rotatingSet D Ω t).indicator f (e w)) =
      (fun w => (rotatingSet D Ω t).indicator f (a*w)) := rfl
  rw [he, rotated_indicator_comp, integral_indicator hD,
    integral_indicator (rotatingSet_measurable hD Ω t)] at h
  exact h.symm

theorem velocity_rotating_covariance {D : Set ℂ} (hD : MeasurableSet D)
    (Ω t : ℝ) (z : ℂ) :
    velocity D Ω t (polarUnit (Ω*t)*z) = polarUnit (Ω*t)*velocity D Ω 0 z := by
  unfold velocity
  rw [integral_rotatingSet_comp hD, rotatingSet_at_time_zero]
  have he (w : ℂ) :
      biotSavartKernel (polarUnit (Ω*t)*z - polarUnit (Ω*t)*w) =
        polarUnit (Ω*t)*biotSavartKernel (z-w) := by
    rw [← mul_sub, biotSavartKernel_rotates (polarUnit_norm _)]
  simp_rw [he, integral_const_mul]

#print axioms velocity_rotating_covariance
end VortexM2
