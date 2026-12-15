import VortexM2.SpanColumn
import VortexM2.SpanFront

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem middle_price (hd : d ∈ Ioc 0 (1/1000000)) :
    IntervalIntegrable (column d (17/100) 5) volume (2*d) (1/100) ∧
    (∫ s in (2*d)..(1/100), column d (17/100) 5 s) ≤
       (7/5 + 17/100*endpointWeight d)*d^2 := by
  have hp := hd.1
  obtain ⟨hi,h⟩ := column_integral d (17/100) 5 hd.1.le (by norm_num)
    (by positivity : 0 < 2*d) (by norm_num : (0:ℝ)<1/100)
  have hl : Real.log (1/100/(2*d)) + 6 ≤ Real.log (Real.pi/d) := by
    have ha : 6 ≤ Real.log ((2:ℝ)^9) := by
      rw [Real.log_pow,Nat.cast_ofNat]
      linarith only [Real.log_two_gt_d9]
    refine (add_le_add le_rfl ha).trans ?_
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le,hp]
  have he : d^3*(2*d)⁻¹ = d^2/2 := by field_simp;ring
  refine ⟨hi,h.trans ?_⟩
  unfold endpointWeight
  linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg d),sq_nonneg d,pow_pos hp 3]


def tailRate (z a : ℝ) := 29/25*z*(314/100) + 63/10*a + 3/20

theorem tail_price (hd : d ∈ Ioc 0 (1/1000000)) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    IntervalIntegrable (last d z a) volume (1/100) Real.pi ∧
    (∫ s in (1/100)..Real.pi, last d z a s) ≤ tailRate z a*d^2 := by
  obtain ⟨hi,h⟩ := column_integral d a 1500 hd.1.le (by norm_num)
    (by norm_num : (0:ℝ)<1/100) Real.pi_pos
  have hh : Real.log (Real.pi/(1/100)) ≤ 63/10 := by
    refine (Real.log_le_log (by positivity) (show Real.pi/(1/100) ≤ (2:ℝ)^9 by
      linarith [Real.pi_lt_d2])).trans ?_
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hj : IntervalIntegrable (fun _ : ℝ => (4-29/25*z)*d^2) volume (1/100) Real.pi :=
    continuous_const.intervalIntegrable _ _
  refine ⟨hi.sub hj,?_⟩
  unfold last tailRate
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [h,mul_le_mul_of_nonneg_right hd.2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left hh (mul_nonneg ha (sq_nonneg d)),
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (mul_nonneg hz (sq_nonneg d)),
    mul_nonneg hz (sq_nonneg d)]

end
end VortexM2.Span
