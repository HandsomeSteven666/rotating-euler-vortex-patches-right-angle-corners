import VortexM2.ArcLog
import VortexM2.ArcMiddle
import VortexM2.ArcWeight

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem price_middle (hd : 0 < d) :
    IntervalIntegrable (middle d) volume (2*d) (3/10) ∧
    (194/100*(endpointWeight d-405/100)-1191/1000)*d ≤
      ∫ s in (2*d)..(3/10), middle d s := by
  have h0 : 0 < 2*d := by positivity
  have h1 : (0:ℝ) < 3/10 := by norm_num
  obtain ⟨h,h',hu⟩ := Tip.powers h0 h1
  have hi := h.const_mul (194/100*d)
  have hj := h'.const_mul (3/2*d^2)
  have hk : IntervalIntegrable (fun _ => 147/100*d) volume (2*d) (3/10) :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(hi.sub hj).sub hk,?_⟩
  unfold middle
  rw [intervalIntegral.integral_sub (hi.sub hj) hk,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos h0 h1,intervalIntegral.integral_const,smul_eq_mul]
  have he : d^2 * (2*d)⁻¹ = d/2 := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left (log_middle hd) hd.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg d),he,sq_nonneg d]

theorem price_far (hd : 0 < d) :
    IntervalIntegrable (far d) volume (3/10) Real.pi ∧
    145/100*d ≤ ∫ s in (3/10)..Real.pi, far d s := by
  have h0 : (0:ℝ) < 3/10 := by norm_num
  have hi := (Tip.powers h0 Real.pi_pos).1.const_mul (3/2:ℝ)
  have hk : IntervalIntegrable (fun _ => (377/1000:ℝ)) volume (3/10) Real.pi :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(hi.sub hk).const_mul _,?_⟩
  unfold far
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hk,
    intervalIntegral.integral_const_mul,integral_inv_of_pos h0 Real.pi_pos,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right log_outer hd.le,hd,
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hd.le]
end
end VortexM2.Arc
