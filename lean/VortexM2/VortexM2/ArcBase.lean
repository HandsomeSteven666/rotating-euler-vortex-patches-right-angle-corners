import VortexM2.ArcWeight

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem mean_A :
    IntervalIntegrable centerA volume 0 Real.pi ∧
    (∫ s in (0:ℝ)..Real.pi, centerA s) = Real.pi^2/3 := by
  have ha : centerA = fun s : ℝ => s - (1/(2*Real.pi))*s^2 := by
    funext s
    unfold centerA
    ring
  have hi : IntervalIntegrable (fun s : ℝ => s) volume 0 Real.pi :=
    continuous_id'.intervalIntegrable _ _
  have hj := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 Real.pi).const_mul (1/(2*Real.pi))
  rw [ha]
  refine ⟨hi.sub hj,?_⟩
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num
  field_simp
  ring

theorem price_base (hd : 0 < d) :
    Integrable (base d) phaseMeasure ∧
    283/100*d ≤ ∫ s, base d s ∂phaseMeasure := by
  have hi : IntervalIntegrable (fun _ => (9/5:ℝ)) volume 0 Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hj := mean_A.1.const_mul (754/1000:ℝ)
  have h : IntervalIntegrable (base d) volume 0 Real.pi := (hi.sub hj).const_mul _
  refine ⟨h.1,?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold base
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,mean_A.2,intervalIntegral.integral_const,smul_eq_mul]
  have hh : 283/100 ≤ 1996/1000*(449/1000)*Real.pi*(9/5-754/1000*Real.pi/3) := by
    linarith only [Real.pi_gt_d2,mul_le_mul_of_nonneg_left Real.pi_lt_d2.le Real.pi_pos.le]
  linarith only [mul_le_mul_of_nonneg_right hh hd.le]

end
end VortexM2.Arc
