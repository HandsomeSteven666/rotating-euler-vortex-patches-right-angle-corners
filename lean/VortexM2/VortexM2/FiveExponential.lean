import VortexM2.SixReduction
import VortexM2.FlowPoint

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev roof : ℝ := 57/20
abbrev gate : ℝ := 51/20
abbrev edge : ℝ := 4/5
abbrev rate : ℝ := 2/((5:ℕ):ℝ)

def offset (y : ℝ) := 2/25-37/100*y
def cover (y : ℝ) := 217/200-67/50*y

theorem start (ht : gate ≤ t) : Real.exp (-t) ≤ 2/25 := by
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ gate by norm_num [gate]) 8
  norm_num [gate,Finset.sum_range_succ,Nat.factorial] at h
  have h' : (51:ℝ)/20 ≤ t := ht
  linarith only [h,Real.exp_le_exp.mpr h']

theorem finish (ht : gate ≤ t) : Real.exp (edge-t) ≤ 23/125 := by
  have he : 7/4 ≤ t-edge := by unfold gate at ht; unfold edge; linarith
  rw [← neg_sub,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/4 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h,Real.exp_le_exp.mpr he]

theorem exp_line (ht : gate ≤ t) (hy : y ∈ Icc 0 edge) :
    Real.exp (y-t) ≤ offset y+y/2 := by
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 5/4) hy.1
  have hq : 0 ≤ 1-5/4*y := by have h := hy.2; unfold edge at h; linarith
  have hc := convexOn_exp.2 (mem_univ (-t)) (mem_univ (edge-t)) hq hp (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-5/4*y)* -t + 5/4*y*(edge-t) = y-t by unfold edge;ring] at hc
  apply hc.trans
  rw [offset]
  linarith only [mul_le_mul_of_nonneg_left (start ht) hq,mul_le_mul_of_nonneg_left (finish ht) hp]

theorem weight_line (hy : y ∈ Icc 0 edge) : weight 5 y ≤ 1-y/3 := by
  have ha : weight 5 edge ≤ 11/15 := by
    rw [weight,neg_mul,show (2/((5:ℕ):ℝ))*edge = 8/25 by norm_num [edge],
      Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 8/25 by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  apply (Flow.linear 5 (by norm_num [edge] : 0 < edge) hy).trans
  have he := mul_le_mul_of_nonneg_right ha hy.1
  unfold edge at he ⊢
  linarith only [he]

end
end VortexM2.Five
