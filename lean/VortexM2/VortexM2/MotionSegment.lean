import VortexM2.MotionShift
import VortexM2.TipIntegrals

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

theorem near_int (hd : d ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (near d) volume 0 (cutoff d) ∧
    (∫ s in (0:ℝ)..cutoff d, near d s) ≤ radius34*d^2*(1820*budget+12960) := by
  have hp := hd.1
  have hr := rp
  obtain ⟨h0,h4,hπ⟩ := cut hd
  have hn (s : ℝ) : 0 ≤ env d s := kernelWEnvelope_nonneg _ _ _ _ (by norm_num)
  have hf : IntervalIntegrable (env d) volume 0 Real.pi := kernelWEnvelope_intervalIntegrable _ _ _
  have hj : IntervalIntegrable (env d) volume 0 (cutoff d) := by
    apply hf.mono_set
    rw [uIcc_of_le h0.le,uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc_right hπ
  have he : (∫ s in (0:ℝ)..cutoff d, env d s) ≤ 600 := by
    apply (intervalIntegral.integral_mono_interval le_rfl h0.le hπ
      (Eventually.of_forall hn) hf).trans
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact (env_int hd).2
  obtain ⟨hi,hh⟩ := log_est hd
  have ia := hi.const_mul (5*d)
  have ib := hj.const_mul (20*radius34*d^2)
  have ic : IntervalIntegrable (fun _ => 240*radius34*d) volume 0 (cutoff d) :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(ia.add ib).add ic,?_⟩
  unfold near
  rw [intervalIntegral.integral_add (ia.add ib) ic,intervalIntegral.integral_add ia ib,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ radius34*d^2 by positivity),
    mul_le_mul_of_nonneg_left h4 (mul_pos hr hp).le]

theorem far_int (hd : d ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (far d) volume (cutoff d) Real.pi ∧
    (∫ s in cutoff d..Real.pi, far d s) ≤
      radius34*d^2*(2520+700*endpointWeight d) := by
  have hp := hd.1
  have hr := rp
  obtain ⟨h0,_,hπ⟩ := cut hd
  have ha : d ≤ cutoff d := le_min (by linarith) hd.2
  have hf : IntervalIntegrable (fun s : ℝ => s⁻¹) volume (cutoff d) Real.pi := by
    apply ContinuousOn.intervalIntegrable_of_Icc hπ
    exact continuousOn_id.inv₀ (fun s hs => (h0.trans_le hs.1).ne')
  have hi : IntervalIntegrable (fun _ => (800:ℝ)) volume (cutoff d) Real.pi :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(hi.add (hf.const_mul 700)).const_mul _,?_⟩
  unfold far
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi (hf.const_mul 700),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos h0 Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold endpointWeight
  linarith only [Real.log_le_log (div_pos Real.pi_pos h0)
    (div_le_div_of_nonneg_left Real.pi_pos.le hp ha),Real.pi_lt_d2,h0]

end
end VortexM2.Motion
