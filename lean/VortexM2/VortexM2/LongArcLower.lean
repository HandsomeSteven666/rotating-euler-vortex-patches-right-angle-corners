import VortexM2.LongArcDiagonal

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem credit (hd : d ∈ Domain) : 67/10 ≤ endpointWeight d := by
  have h0 := hd.1
  have h : Real.exp (7/10) ≤ 21/10 := by
    have hb := Real.exp_bound' (x := (7/10:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    linarith
  have he : Real.exp (57/10) ≤ 314 := by
    rw [show (57/10:ℝ) = (5:ℕ)*1+7/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _) h
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have ha : 57/10 ≤ Real.log (Real.pi/d) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact he.trans ((le_div_iff₀ h0).mpr (by linarith [hd.2,Real.pi_gt_d2]))
  unfold endpointWeight
  linarith

theorem lower3 (hd : d ∈ Domain) : 88/1000 ≤ diag 3 (graph c3 0) d := by
  refine diag_lower (by decide) Arc.shape3 (by norm_num : (18/100:ℝ) ≤ 1) peak3
    three_line (by norm_num) (by norm_num) (by norm_num) hd ?_
  have hb : 283/100 ≤ baseCoeff (449/1000) (9/5) (754/1000) := by
    unfold baseCoeff
    linarith only [Real.pi_gt_d4,mul_le_mul_of_nonneg_left Real.pi_lt_d4.le Real.pi_pos.le]
  have hl := credit hd
  have hp : 0 ≤ endpointWeight d := by linarith
  unfold coeff tailCoeff cuspCoeff
  linarith only [hb,hl,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hp]

theorem lower4 (hd : d ∈ Domain) : 114/1000 ≤ diag 4 (graph c4 0) d := by
  refine diag_lower (by decide) Arc.shape4 (by norm_num : (7/100:ℝ) ≤ 1) peak4
    four_line (by norm_num) (by norm_num) (by norm_num) hd ?_
  have hb : 364/100 ≤ baseCoeff (606/1000) (3/2) (515/1000) := by
    unfold baseCoeff
    linarith only [Real.pi_gt_d4,mul_le_mul_of_nonneg_left Real.pi_lt_d4.le Real.pi_pos.le]
  have hl := credit hd
  have hp : 0 ≤ endpointWeight d := by linarith
  unfold coeff tailCoeff cuspCoeff
  linarith only [hb,hl,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hp]

#print axioms lower3
#print axioms lower4

end
end VortexM2.LongArc
