import VortexM2.DiskPotentialPolar
import VortexM2.StreamPotentialIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set MeasureTheory
namespace VortexM2

noncomputable def unitComplexRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ := by
  have h0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  refine
    { toLinearEquiv :=
        { toFun := fun z => u * z
          invFun := fun z => u⁻¹ * z
          left_inv := fun z => by
            change u⁻¹ * (u * z) = z
            rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
          right_inv := fun z => by
            change u * (u⁻¹ * z) = z
            rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
          map_add' := fun x y => mul_add u x y
          map_smul' := fun k z => by simp only [RingHom.id_apply, Algebra.smul_def]; ring }
      norm_map' := fun z => by dsimp; rw [norm_mul, hu, one_mul] }

theorem unitComplexRotation_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    unitComplexRotation u hu z = u * z := rfl

theorem disk_log_potential (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) :
    (∫ w in Metric.ball (0 : ℂ) 1, Real.log ‖z-w‖) =
      (2 * Real.pi) * ((‖z‖ ^ 2 - 1) / 4) := by
  let a := ‖z‖
  let u : ℂ := z / (a : ℂ)
  have ha : 0 < a := norm_pos_iff.mpr hz
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact div_self ha.ne'
  have hzu : u * (a : ℂ) = z := div_mul_cancel₀ z hac
  let B := Metric.ball (0 : ℂ) 1
  let f : ℂ → ℝ := B.indicator (fun w => Real.log ‖z-w‖)
  let g : ℂ → ℝ := B.indicator (fun w => Real.log ‖(a : ℂ)-w‖)
  let e := unitComplexRotation u hu
  have he (w : ℂ) : f (e w) = g w := by
    have hmem : e w ∈ B ↔ w ∈ B := by
      simp only [B, Metric.mem_ball, dist_zero_right, e, unitComplexRotation_apply,
        norm_mul, hu, one_mul]
    by_cases hw : w ∈ B
    · change B.indicator _ (e w) = B.indicator _ w
      rw [indicator_of_mem (hmem.2 hw), indicator_of_mem hw]
      rw [show e w = u*w from rfl, ← hzu, ← mul_sub, norm_mul, hu, one_mul]
    · change B.indicator _ (e w) = B.indicator _ w
      rw [indicator_of_not_mem (fun h => hw (hmem.1 h)), indicator_of_not_mem hw]
  have hrot := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
  have hb : MeasurableSet B := measurableSet_ball
  rw [show (fun x => f (e x)) = g from funext he] at hrot
  unfold f g at hrot
  simp only [integral_indicator hb] at hrot
  rw [← hrot]
  apply disk_log_potential_at_real a ha hz1
  exact log_norm_integrableOn_of_bounded measurableSet_ball Metric.isBounded_ball _

#print axioms disk_log_potential
end VortexM2
