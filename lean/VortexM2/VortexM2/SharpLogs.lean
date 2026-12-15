import VortexM2.SharpMoney

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem exp_0 : Real.exp (29/100) ≤ 1337/1000 := by
  have h := Real.exp_bound' (x := (29/100:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem exp_1 : Real.exp (95/100) ≤ 2588/1000 := by
  have h := Real.exp_bound' (x := (95/100:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem exp_2 : Real.exp (15/100) ≤ 1163/1000 := by
  have h := Real.exp_bound' (x := (15/100:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem exp_3 : Real.exp (916/1000) ≤ 5/2 := by
  have h := Real.exp_bound' (x := (916/1000:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem wide : 329/100 ≤ Real.log ((1/5)/endY) := by
  unfold endY
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  rw [show (329/100:ℝ)=(3:ℕ)*1+29/100 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 3)
    exp_0 (Real.exp_pos _).le (by positivity)).trans (by norm_num)

theorem full : 916/1000 ≤ Real.log ((1/2)/(1/5)) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  exact exp_3.trans (by norm_num)

theorem basic_price (hd : d ∈ Span) : 507/100 ≤ priceSum d := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have hi : 195/100 ≤ Real.log (endY/start d) := by
    apply (Real.le_log_iff_exp_le (div_pos (by norm_num [endY]) hp)).mpr
    rw [show (195/100:ℝ)=1+95/100 by norm_num,Real.exp_add]
    apply (mul_le_mul Wall.exp_one exp_1 (Real.exp_pos _).le (by norm_num)).trans
    rw [le_div_iff₀ hp,endY,start]
    linarith [hd.2]
  unfold priceSum
  linarith only [hi,wide,full]

theorem price5 (hd : d ∈ Ioc 0 (11/100000)) : 714/100 ≤ priceSum d := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have hi : 415/100 ≤ Real.log (endY/start d) := by
    apply (Real.le_log_iff_exp_le (div_pos (by norm_num [endY]) hp)).mpr
    rw [show (415/100:ℝ)=(4:ℕ)*1+15/100 by norm_num,Real.exp_add,Real.exp_nat_mul]
    apply (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4)
      exp_2 (Real.exp_pos _).le (by positivity)).trans
    rw [le_div_iff₀ hp,endY,start]
    linarith [hd.2]
  unfold priceSum
  linarith only [hi,wide,full]

theorem price67 (hd : d ∈ Ioc 0 (1/8000)) : 6999/1000 ≤ priceSum d := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have hi : 4 ≤ Real.log (endY/start d) := by
    apply (Real.le_log_iff_exp_le (div_pos (by norm_num [endY]) hp)).mpr
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4).trans
    rw [le_div_iff₀ hp,endY,start]
    linarith [hd.2]
  unfold priceSum
  linarith only [hi,wide,full]

end
end VortexM2.Sharp
