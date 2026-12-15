import VortexM2.MotionEnvelope
import VortexM2.AxisFrontIntegral

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem log_bound : nearLogCap ≤ 40 := by
  have hl : Real.log (500*Real.cosh (5*Real.pi)) ≤ 30 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have ha : Real.log 500 ≤ 9 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<500)
        (by norm_num : (500:ℝ) ≤ 2^9)
      rw [Real.log_pow,Nat.cast_ofNat] at h
      linarith only [h,Real.log_two_lt_d9]
    have hb : Real.cosh (5*Real.pi) ≤ Real.exp (5*Real.pi) := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_le_exp.mpr (by linarith [Real.pi_pos] :
        -(5*Real.pi) ≤ 5*Real.pi)]
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_exp] at he
    linarith only [ha,he,Real.pi_lt_four]
  have hm := Motion.cap_log
  unfold radialLogCap at hm
  unfold nearLogCap
  linarith only [hl,hm,Real.log_nonneg (by linarith [Real.one_le_cosh (2*(16/5))] :
    1 ≤ Real.cosh (2*(16/5))+1)]

theorem abs_log (hc : |a| ≤ 1) :
    (∫ s in (0:ℝ)..4, |Real.log (s-a)|) ≤ 43 := by
  refine le_trans ?_ Motion.abs_int
  unfold absoluteLogEnvelope
  rw [intervalIntegral.integral_comp_sub_right (a:=(0:ℝ)) (b:=4) (fun s => |Real.log s|) a]
  apply intervalIntegral.integral_mono_interval
  · linarith [(abs_le.mp hc).2,Real.pi_gt_three]
  · linarith
  · linarith [(abs_le.mp hc).1,Real.pi_gt_three]
  · exact Eventually.of_forall (fun s => abs_nonneg _)
  · exact intervalIntegral.intervalIntegrable_log'.abs

theorem near_cost :
    20*(∫ x in (0:ℝ)..4, nearWEnvelope x)+16*nearAngularCap ≤ 25000 := by
  have ha : IntervalIntegrable (fun _ : ℝ => 4*Real.pi+4*nearLogCap) volume 0 4 :=
    continuous_const.intervalIntegrable _ _
  have hi : IntervalIntegrable Real.log volume 0 4 := intervalIntegral.intervalIntegrable_log'
  have hb := hi.abs.const_mul (4:ℝ)
  have hc := (log_shift_intervalIntegrable 1 0 4).abs.const_mul (2:ℝ)
  have hh : IntervalIntegrable (fun x => 2 * |Real.log (x+1)|) volume 0 4 := by
    simpa only [sub_neg_eq_add] using (log_shift_intervalIntegrable (-1) 0 4).abs.const_mul (2:ℝ)
  have h1 := abs_log (a:=0) (by norm_num)
  have h2 := abs_log (a:=1) (by norm_num)
  have h3 := abs_log (a:= -1) (by norm_num)
  simp only [sub_zero] at h1
  simp only [sub_neg_eq_add] at h3
  unfold nearWEnvelope nearAngularCap
  rw [intervalIntegral.integral_add ((ha.add hb).add hc) hh,
    intervalIntegral.integral_add (ha.add hb) hc,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith only [log_bound,h1,h2,h3,Real.pi_lt_four,
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]

end
end VortexM2.Limit
