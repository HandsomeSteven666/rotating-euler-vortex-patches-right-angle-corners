import VortexM2.LogMean
import VortexM2.AngularSpeed

open MeasureTheory
namespace VortexM2

theorem kernelN_angle_pos {y : ℝ} (hy : y ≠ 0) (s : ℝ) : 0 < kernelN s y := by
  unfold kernelN
  exact sub_pos.mpr ((Real.cos_le_one s).trans_lt (Real.one_lt_cosh.mpr hy))

theorem log_kernelN_continuous {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun s => Real.log (kernelN s y)) :=
  (continuous_const.sub Real.continuous_cos).log (fun s => (kernelN_angle_pos hy s).ne')

theorem kernelW_angle_continuous (d t y : ℝ) (hy : 0 < y) (hdiag : t ≠ y) :
    Continuous (fun s => kernelW d t s y) := by
  have hk := log_kernelN_continuous (sub_ne_zero.mpr hdiag)
  have h : (fun s => kernelW d t s y) = fun s =>
      (2*t+2*Real.log (kernelN s y)) -
        (Real.log (kernelN (s-d) (t-y)) + Real.log (kernelN (s+d) (t-y))) := by
    funext s
    unfold kernelW kernelDminus kernelDplus kernelN
    ring
  rw [h]
  exact (continuous_const.add (continuous_const.mul (log_kernelN_continuous hy.ne'))).sub
    ((hk.comp (continuous_id.sub continuous_const)).add (hk.comp (continuous_id.add continuous_const)))

theorem kernelW_angle_mean (d t y : ℝ) (hy : 0 < y) (hdiag : t ≠ y) :
    (∫ s in (0 : ℝ)..Real.pi, kernelW d t s y) = 4*Real.pi*min t y := by
  have hk := log_kernelN_continuous (sub_ne_zero.mpr hdiag)
  have hphase : Continuous (fun s => Real.log (kernelN (s-d) (t-y)) +
      Real.log (kernelN (s+d) (t-y))) :=
    (hk.comp (continuous_id.sub continuous_const)).add (hk.comp (continuous_id.add continuous_const))
  have h : (fun s => kernelW d t s y) = fun s =>
      (2*t+2*Real.log (kernelN s y)) -
        (Real.log (kernelN (s-d) (t-y)) + Real.log (kernelN (s+d) (t-y))) := by
    funext s
    unfold kernelW kernelDminus kernelDplus kernelN
    ring
  rw [h]
  have h2 : Continuous (fun s => 2*Real.log (kernelN s y)) := continuous_const.mul (log_kernelN_continuous hy.ne')
  have h1 : Continuous (fun _ : ℝ => 2*t) := continuous_const
  rw [intervalIntegral.integral_sub ((h1.add h2).intervalIntegrable _ _) (hphase.intervalIntegrable _ _),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  rw [show (∫ s in (0:ℝ)..Real.pi, 2 * Real.log (kernelN s y)) =
    2 * (∫ s in (0:ℝ)..Real.pi, Real.log (kernelN s y)) from intervalIntegral.integral_const_mul _ _]
  rw [kernelN_log_half_mean hy, kernelN_log_shifted_pair_mean (sub_ne_zero.mpr hdiag) d,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  rcases le_total t y with hty | hyt
  · rw [min_eq_left hty, abs_of_nonpos (sub_nonpos.mpr hty)]
    ring
  · rw [min_eq_right hyt, abs_of_nonneg (sub_nonneg.mpr hyt)]
    ring

theorem corrected_angle_mean (d t y : ℝ) (hy : 0 < y) (hdiag : t ≠ y) :
    (∫ s in (0 : ℝ)..Real.pi, kernelCorrected d t s y) =
      4*Real.pi*(min t y - correctionH t) := by
  have hc : Continuous (fun s => (2*correctionH t)*kernelU s y) :=
    continuous_const.mul (kernelU_angle_continuous hy)
  unfold kernelCorrected
  rw [intervalIntegral.integral_sub ((kernelW_angle_continuous d t y hy hdiag).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), kernelW_angle_mean d t y hy hdiag,
    intervalIntegral.integral_const_mul, kernelU_half_mean hy]
  ring

end VortexM2
#print axioms VortexM2.kernelW_angle_mean
#print axioms VortexM2.corrected_angle_mean
