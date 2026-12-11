import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory
namespace VortexM2

noncomputable def radialKernelError (ε : ℝ) (z : ℂ) : ℝ :=
  ε^2 / (‖z‖*(‖z‖^2+ε^2))

theorem integral_radial_nonneg_complex (f : ℝ → ℝ) :
    (∫ z : ℂ, f ‖z‖) = (2*Real.pi) * ∫ r in Ioi (0 : ℝ), r*f r := by
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f |p.1| := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ r in Ioi (0 : ℝ), r * f |r|) * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      change (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * f |p.1| ∂((volume : Measure ℝ).prod volume)) = _
      rw [← setIntegral_prod_mul]
      simp only [mul_one]
    _ = _ := by
      have h : (∫ r in Ioi (0 : ℝ), r * f |r|) = ∫ r in Ioi (0 : ℝ), r * f r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change r * f |r| = r * f r
        rw [abs_of_pos (show 0 < r from hr)]
      rw [h]
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
        sub_neg_eq_add, smul_eq_mul, mul_one]
      ring

theorem radialKernelError_mass {ε : ℝ} (he : 0 < ε) :
    (∫ z : ℂ, radialKernelError ε z) = Real.pi^2 * ε := by
  have hr : (∫ r in Ioi (0 : ℝ), (ε^2)/(r^2+ε^2)) = ε * (Real.pi/2) := by
    let f : ℝ → ℝ := fun x => (1+x^2)⁻¹
    have hs := integral_comp_mul_left_Ioi f 0 (inv_pos.2 he)
    simp only [mul_zero, inv_inv, smul_eq_mul, f] at hs
    rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero] at hs
    rw [← hs]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    field_simp [he.ne']
    ring
  have hh := integral_radial_nonneg_complex (fun r : ℝ => ε^2/(r*(r^2+ε^2)))
  change (∫ z : ℂ, radialKernelError ε z) =
    (2*Real.pi) * ∫ r in Ioi (0 : ℝ), r * (ε^2/(r*(r^2+ε^2))) at hh
  rw [hh]
  have heq : (∫ r in Ioi (0 : ℝ), r * (ε^2 / (r*(r^2+ε^2)))) =
      ∫ r in Ioi (0 : ℝ), ε^2/(r^2+ε^2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hr
    field_simp [hr0.ne']
    ring
  rw [heq,hr]
  ring

theorem radialKernelError_integrable {ε : ℝ} (he : 0 < ε) :
    Integrable (radialKernelError ε) := by
  by_contra h
  have hh := radialKernelError_mass he
  rw [integral_undef h] at hh
  have hp : 0 < Real.pi^2*ε := mul_pos (pow_pos Real.pi_pos _) he
  linarith

#print axioms radialKernelError_mass
end VortexM2
