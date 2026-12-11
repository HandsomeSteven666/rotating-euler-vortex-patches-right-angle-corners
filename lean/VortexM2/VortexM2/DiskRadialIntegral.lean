import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory
namespace VortexM2

theorem integral_radius_log (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, r * Real.log r) =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) -
      (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have hp : 0 < r := ha.trans_le hr.1
    have hu : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
      convert (((hasDerivAt_id r).pow 2).div_const 2) using 1 ; simp
    have hv : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (r / 2) r := by
      convert (((hasDerivAt_id r).pow 2).div_const 4) using 1 ; simp ; ring
    convert (hu.mul (Real.hasDerivAt_log hp.ne')).sub hv using 1
    field_simp
    ; ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuous_id.continuousOn.mul
      (continuous_id.continuousOn.log (fun r hr => (ha.trans_le hr.1).ne'))

theorem disk_radial_log_max (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ r in (0 : ℝ)..1, r * Real.log (max a r)) = (a ^ 2 - 1) / 4 := by
  have hci : Continuous (fun r : ℝ => r * Real.log (max a r)) :=
    continuous_id.mul ((continuous_const.max continuous_id).log
      (fun r => (ha.trans_le (le_max_left a r)).ne'))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hci.intervalIntegrable 0 a) (hci.intervalIntegrable a 1)]
  have hl : (∫ r in (0 : ℝ)..a, r * Real.log (max a r)) =
      ∫ r in (0 : ℝ)..a, r * Real.log a := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ha.le] at hr
    simp only [max_eq_left hr.2]
  have hu : (∫ r in a..1, r * Real.log (max a r)) =
      ∫ r in a..1, r * Real.log r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ha1] at hr
    simp only [max_eq_right hr.1]
  rw [hl, hu, intervalIntegral.integral_mul_const, integral_id, integral_radius_log _ _ ha ha1]
  simp
  ring

#print axioms integral_radius_log
#print axioms disk_radial_log_max

end VortexM2
