import VortexM2.TipIntegrals

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem log_d (hd : d ∈ Cell.Tiny) : 15 ≤ Real.log ((1/100)/d) := by
  have h : Real.exp (-5) ≤ 1/100 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (100:ℝ) ≤ (27/10)^5) (pow_le_pow_left₀ (by norm_num) exp1 _)
  rw [Real.log_div (by norm_num) hd.1.ne']
  linarith only [(Real.le_log_iff_exp_le (by norm_num)).mpr h,(Real.log_le_iff_le_exp hd.1).mpr hd.2]

theorem log_40 : 7/2 ≤ Real.log ((2/5)/(1/100)) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  have h : Real.exp 7 ≤ 1600 := by
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _).trans (by norm_num)
  rw [show (7:ℝ) = 7/2 + 7/2 by norm_num,Real.exp_add] at h
  nlinarith

theorem price1 (hd : d ∈ Cell.Tiny) :
    IntervalIntegrable (ring1 d) volume d (1/100) ∧
    347/20*d ≤ ∫ s in d..(1/100), ring1 d s := by
  have hp := hd.1
  have hq : (0:ℝ) < 1/100 := by norm_num
  obtain ⟨h,h',hu⟩ := powers hp hq
  have hi := h.const_mul (139/100*d)
  have hj := h'.const_mul (7/2*d^2)
  refine ⟨hi.sub hj,?_⟩
  unfold ring1
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos hp hq]
  have he : d^2 * d⁻¹ = d := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left (log_d hd) hp.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg d),he]

theorem price2 (hd : d ∈ Cell.Tiny) :
    IntervalIntegrable (ring2 d) volume (1/100) (2/5) ∧
    21/8*d ≤ ∫ s in (1/100)..(2/5), ring2 d s := by
  have hp : (0:ℝ) < 1/100 := by norm_num
  have hq : (0:ℝ) < 2/5 := by norm_num
  refine ⟨(powers hp hq).1.const_mul (3/4*d),?_⟩
  unfold ring2
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hp hq]
  linarith only [mul_le_mul_of_nonneg_left log_40 hd.1.le]

end
end VortexM2.Tip
