import VortexM2.EdgeNearIntegral

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem end_log (hd : d ∈ Zone) (ht : largeT d t) : 12 ≤ Real.log (endY/(t+d)) := by
  have ht0 := (bounds hd ht).1
  have hp := hd.1
  have hy : 0 < endY := by norm_num [endY]
  have h : Real.exp 12 ≤ 163700 := by
    have hh : Real.exp 1 ≤ 2719/1000 := by linarith [Real.exp_one_lt_d9]
    rw [show (12:ℝ) = (12:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hh 12).trans (by norm_num)
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  apply h.trans
  rw [le_div_iff₀ (by positivity)]
  unfold endY
  linarith [hd.2,ht.2]

theorem discount_int (hd : d ∈ Zone) (ht : largeT d t) :
    Integrable (discount d t) (heightMeasure (8/5)) ∧
    273/50*d^2 ≤ ∫ y, discount d t y ∂heightMeasure (8/5) := by
  have hp := add_pos (bounds hd ht).1 hd.1
  have he : 0 < endY := by norm_num [endY]
  obtain ⟨hi,hh⟩ := crop hp.le (bounds hd ht).2.2.1 (by norm_num [endY])
    ((Tip.powers hp he).1.const_mul (39/100*d^2))
  have hf : (0:ℝ) < 1/5 := by norm_num
  obtain ⟨hj,hk⟩ := crop he.le (by norm_num [endY] : endY ≤ 1/5) (by norm_num)
    ((Tip.powers he hf).1.const_mul (28/100*d^2))
  refine ⟨hi.add hj,?_⟩
  unfold discount
  rw [integral_add hi hj,hh,hk,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hp he,integral_inv_of_pos he hf]
  linarith only [mul_le_mul_of_nonneg_left (end_log hd ht) (sq_nonneg d),
    mul_le_mul_of_nonneg_left wide_log (sq_nonneg d),sq_nonneg d]

theorem brief (hd : d ∈ Zone) (ht : largeT d t) :
    Real.log ((8/5-t)/d)-Real.log ((8/5)/(t+d)) ≤ 41/50 := by
  have hp := hd.1
  have ht0 := (bounds hd ht).1
  have h0 : 0 < 8/5-t := by linarith [(bounds hd ht).2.2.2]
  have he : (226:ℝ)/100 ≤ Real.exp (41/50) := by
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 41/50) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  have hh := (Real.log_le_iff_le_exp (div_pos (add_pos ht0 hp) hp)).mpr
    (le_trans ((div_le_iff₀ hp).mpr (by linarith [ht.2])) he)
  rw [Real.log_div (by positivity) hp.ne'] at hh
  rw [Real.log_div h0.ne' hp.ne',Real.log_div (by norm_num) (by positivity)]
  linarith only [hh,Real.log_le_log h0 (sub_le_self (8/5) ht0.le)]

end
end VortexM2.Edge
