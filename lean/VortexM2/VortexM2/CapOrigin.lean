import VortexM2.CapConvex

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
theorem caps (hm : 9 ≤ m) : 4 ≤ capFor m ∧ capFor m ≤ 51/10 := by
  simp only [capFor,if_neg (by omega : ¬ m ≤ 8)]
  split_ifs <;> norm_num

theorem small_b (hm : 9 ≤ m) : (2/(m:ℝ))*capFor m ≤ 6/5 := by
  have hp : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hb : (2/(m:ℝ)) ≤ 2/9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  exact (mul_le_mul hb (caps hm).2 (by linarith [(caps hm).1]) (by norm_num)).trans (by norm_num)

theorem large_A (hm : 9 ≤ m) : 20/11 ≤ height m (capFor m) := by
  let b := 2/(m:ℝ)
  let v := capFor m
  have hb : 0 < b := Vertical.rate_pos (by omega)
  have hv : 4 ≤ v := (caps hm).1
  have hu : b*v ≤ 6/5 := small_b hm
  have he := Real.add_one_le_exp (b*v)
  have hp' : 0 < b*v+1 := by nlinarith
  have h : 20/11*b ≤ 1 - 1/(b*v+1) := by
    rw [le_sub_comm,div_le_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_left hu hb.le,mul_le_mul_of_nonneg_left hv hb.le]
  change 20/11 ≤ (1-Real.exp (-b*v))/b
  rw [le_div_iff₀ hb,neg_mul,Real.exp_neg]
  exact h.trans (sub_le_sub_left (by rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos _) hp').mpr he) _)

theorem neg_origin (hM : 4 ≤ M) (hA : 20/11 ≤ A) : B A M 0 < 0 := by
  have h1 := Real.add_one_le_exp 1
  have h2 : 16 ≤ Real.exp M := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hM)
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ Real.exp 1) _)
  have h3 : 7/16 * Real.exp M ≤ kernelN 0 M := by
    rw [kernelN,Real.cos_zero,Real.cosh_eq]
    linarith [Real.exp_pos (-M)]
  have hb : 18/7 ≤ Real.exp 1 := by
    calc
      _ ≤ ((11:ℝ)/10)^10 := by norm_num
      _ ≤ (Real.exp (1/10))^10 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1/10)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : 32/7 < Real.exp A := by
    rw [show A = 1 + (A-1) by ring,Real.exp_add]
    exact lt_of_lt_of_le (by norm_num : (32:ℝ)/7 < 18/7*(20/11))
      (mul_le_mul hb (by linarith [Real.add_one_le_exp (A-1)])
        (by norm_num) (Real.exp_pos _).le)
  have hx : 0 < kernelN 0 M := lt_of_lt_of_le (by positivity) h3
  have ha : M + Real.log 2 < A + Real.log (kernelN 0 M) := by
    rw [← Real.exp_lt_exp,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_log hx]
    exact lt_of_eq_of_lt (by ring : Real.exp M * 2 = 32/7*(7/16*Real.exp M))
      ((mul_lt_mul_of_pos_right h4 (by positivity : 0 < 7/16*Real.exp M)).trans_le
        (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  rw [B,sub_zero,show kernelU Real.pi 0 = 1 by simp [kernelU],
    show kernelN Real.pi 0 = 2 by norm_num [kernelN]]
  linarith
#print axioms neg_origin

end
end VortexM2.Barrier
