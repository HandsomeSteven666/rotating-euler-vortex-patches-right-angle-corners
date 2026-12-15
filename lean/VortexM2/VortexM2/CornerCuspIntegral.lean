import VortexM2.CornerCusp

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem cusp_cost (hd : 0 < d) :
    IntervalIntegrable (cusp d) volume 0 (8*d) ∧
    (∫ s in (0:ℝ)..(8*d), cusp d s) ≤ 55*d := by
  have hi : IntervalIntegrable (fun _ => (4:ℝ)) volume 0 (8*d) :=
    continuous_const.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ => Real.log (8*d)) volume 0 (8*d) :=
    continuous_const.intervalIntegrable _ _
  have hk := log_shift_intervalIntegrable d 0 (8*d)
  have h7 : Real.log 8 - Real.log 7 ≤ 1/7 := by
    linarith only [Tip.tangent (P := 8) (R := 7) (by norm_num) (by norm_num)]
  have h8 : Real.log 8 ≤ 5/2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine ⟨hi.add ((hj.sub hk).const_mul _),?_⟩
  unfold cusp
  rw [intervalIntegral.integral_add hi ((hj.sub hk).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hj hk,
    intervalIntegral.integral_comp_sub_right Real.log,zero_sub,show 8*d-d=7*d by ring,
    integral_log,Real.log_neg_eq_log,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hd.ne',Real.log_mul (by norm_num) hd.ne']
  linarith only [mul_le_mul_of_nonneg_right h7 hd.le,mul_le_mul_of_nonneg_right h8 hd.le]

end
end VortexM2.Corner
