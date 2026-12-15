import VortexM2.ArcBounds

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem credit (hd : d ∈ Inner) : 113/10 ≤ endpointWeight d := by
  have h0 := hd.1
  have h : Real.exp (3/10) ≤ 136/100 := by
    have hb := Real.exp_bound' (x := (3/10:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    linarith
  have he : Real.exp (103/10) ≤ 31000 := by
    rw [show (103/10:ℝ) = (10:ℕ)*1+3/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _) h
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have ha : 103/10 ≤ Real.log (Real.pi/d) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact he.trans ((le_div_iff₀ h0).mpr (by linarith [hd.2,Real.pi_gt_d2]))
  unfold endpointWeight
  linarith

theorem log_outer : 234/100 ≤ Real.log (Real.pi/(3/10)) := by
  have h : Real.exp (34/100) ≤ 141/100 := by
    have hb := Real.exp_bound' (x := (34/100:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    linarith
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  rw [show (234/100:ℝ) = 1+1+34/100 by norm_num,Real.exp_add,Real.exp_add]
  refine (mul_le_mul (mul_self_le_mul_self (Real.exp_pos _).le Wall.exp_one) h
    (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [Real.pi_gt_d2]

theorem log_gap_const : Real.log (Real.pi/(3/20)) ≤ 305/100 := by
  have h : 2718/1000 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : 105/100 ≤ Real.exp (5/100) := by linarith only [Real.add_one_le_exp (5/100)]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [show (305/100:ℝ) = (3:ℕ)*1+5/100 by norm_num,Real.exp_add,Real.exp_nat_mul]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) h 3) he
    (by norm_num) (by positivity))
  linarith only [Real.pi_lt_d4]

theorem log_middle (hd : 0 < d) :
    endpointWeight d - 405/100 ≤ Real.log ((3/10)/(2*d)) := by
  have he : Real.pi/d = (Real.pi/(3/20))*((3/10)/(2*d)) := by ring
  rw [endpointWeight,he,Real.log_mul (by positivity) (by positivity)]
  linarith only [log_gap_const]

end
end VortexM2.Arc
