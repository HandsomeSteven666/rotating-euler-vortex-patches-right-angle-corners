import VortexM2.ContactArcLower
import VortexM2.EdgeSegment

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem first_log (hd : d ∈ Arc.Inner) : 21/5 ≤ Real.log (endY / start d) := by
  have he : Real.exp (1/5) ≤ 5/4 := by
    have h := Real.exp_bound' (x := (1/5:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have h1 : Real.exp (21/5) ≤ 70 := by
    rw [show (21/5:ℝ) = (4:ℕ)*1+1/5 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have ht : 0 < endY := by norm_num [endY]
  apply (Real.le_log_iff_exp_le (div_pos ht hp)).mpr
  apply h1.trans
  rw [le_div_iff₀ hp]
  unfold start endY
  linarith [hd.2]

theorem payment_int (hd : d ∈ Arc.Inner) :
    Integrable (payment d) (heightMeasure (8/5)) ∧
    2569/1000*d^2 ≤ ∫ y, payment d y ∂heightMeasure (8/5) := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have he : 0 < endY := by norm_num [endY]
  have ha : start d ≤ endY := by unfold start endY; linarith [hd.2]
  obtain ⟨hi,hh⟩ := crop hp.le ha (by norm_num [endY])
    ((Tip.powers hp he).1.const_mul (169/500*d^2))
  have hf : (0:ℝ) < 1/5 := by norm_num
  obtain ⟨hj,hk⟩ := crop he.le (by norm_num [endY] : endY ≤ 1/5) (by norm_num)
    ((Tip.powers he hf).1.const_mul (302/1000*d^2))
  have hl : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hn,ho⟩ := crop hf.le (by norm_num : (1:ℝ)/5 ≤ 1/2) (by norm_num)
    ((Tip.powers hf hl).1.const_mul (187/1000*d^2))
  refine ⟨(hi.add hj).add hn,?_⟩
  unfold payment
  erw [integral_add (hi.add hj) hn]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,hh,hk,ho,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hp he,integral_inv_of_pos he hf,integral_inv_of_pos hf hl]
  linarith only [mul_le_mul_of_nonneg_left (first_log hd) (sq_nonneg d),
    mul_le_mul_of_nonneg_left wide_log (sq_nonneg d),
    mul_le_mul_of_nonneg_left half_log (sq_nonneg d),sq_nonneg d]

end
end VortexM2.ContactArc
