import VortexM2.FiveFront

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem shift_high : shift ≤ 1 := by
  have ha : weight 5 level ≤ 2/3 := by
    rw [weight,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    change (1:ℝ)*3 ≤ 2*Real.exp (rate*level)
    exact le_trans (by norm_num : (1:ℝ)*3 ≤ 2*(1552/1000))
      (mul_le_mul_of_nonneg_left expL.1 (by norm_num))
  have hb : 3/10 ≤ weight 5 roof := by
    rw [weight,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    change 3*Real.exp (rate*roof) ≤ (1:ℝ)*10
    exact (mul_le_mul_of_nonneg_left expR.2 (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)
  unfold shift height
  push_cast
  linarith only [ha,hb]

theorem u_slope (hy : level ≤ y) (s : ℝ) : shift * kernelUy s y ≤ 2/5 := by
  have h : 33/20 ≤ Real.cosh y := by
    apply le_trans _ (Real.cosh_le_cosh.mpr (show |level| ≤ |y| by
      rw [abs_of_pos inside.1,abs_of_pos (inside.1.trans_le hy)]; exact hy))
    have ha : 3/10 ≤ Real.exp (-level) := by
      rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
      linarith only [expT.2]
    rw [Real.cosh_eq]
    linarith only [expT.1,ha]
  have he : kernelUy s y ≤ 2/5 := by
    rw [kernelUy,div_le_iff₀ (sq_pos_of_pos (kernelN_angle_pos (inside.1.trans_le hy).ne' s)),
      kernelN]
    linarith only [pow_le_pow_left₀ (by norm_num) h 2,sq_nonneg (Real.cos s+Real.cosh y/4)]
  exact (mul_le_mul_of_nonneg_left he
    ((by norm_num : (0:ℝ) ≤ 81/100).trans shift_low)).trans
    (mul_le_of_le_one_left (by norm_num) shift_high)

def slope (v : ℝ) := Real.sinh v/(Real.cosh v+1)

theorem slope_pos (hv : 0 ≤ v) : 0 ≤ slope v :=
  div_nonneg (Real.sinh_nonneg_iff.mpr hv) (by positivity)

theorem slope_large (hv : 7/8 ≤ v) : 2/5 ≤ slope v := by
  have he : 7/3 ≤ Real.exp v := by
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/8 by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h,Real.exp_le_exp.mpr hv]
  have hh : Real.exp (-v) ≤ 3/7 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [slope,le_div_iff₀ (by positivity),Real.sinh_eq,Real.cosh_eq]
  linarith

theorem two_slopes (hy : y ∈ Icc level roof) :
    2/5 ≤ slope (y-level) + slope (roof-y) := by
  rcases le_total (7/8) (y-level) with h|h
  · exact (slope_large h).trans (le_add_of_nonneg_right (slope_pos (sub_nonneg.mpr hy.2)))
  apply le_add_of_nonneg_of_le (slope_pos (sub_nonneg.mpr hy.1))
  apply slope_large
  unfold level at h
  unfold roof
  linarith

end
end VortexM2.Five
