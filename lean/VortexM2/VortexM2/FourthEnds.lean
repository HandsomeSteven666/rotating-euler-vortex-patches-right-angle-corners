import VortexM2.FourthTail

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

abbrev drop (t : ℝ) := Real.exp (-(1/2)*t)

theorem decay_drop (ht : 0 ≤ t) : decay t = drop t ^ 2 := by
  rw [decay,abs_of_nonneg ht,drop,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem left_moment (ht : 0 ≤ t) (n : ℕ) :
    moment 0 t 0 n = (1 - drop t * (drop t ^ 2)^n)/(n + 1/2) := by
  have h : (-1:ℝ)*n-1/2 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  unfold moment mass weight
  rw [show (2:ℝ)/((4:ℕ):ℝ) = 1/2 by norm_num,
    Five.moment_eq ht h (Five.beyond le_rfl),zero_sub,sub_self]
  rw [show decay (-t) = decay t by simp [decay],decay_drop ht,
    show decay 0 = 1 by simp [decay],one_pow,mul_zero,Real.exp_zero,mul_one,
    show (-1:ℝ)*n-1/2 = -(n+1/2) by ring,div_neg,← neg_div,neg_sub]

theorem right_moment (ht : 0 ≤ t) (hn : 0 < n) :
    moment 0 t t n = (drop t - (drop t ^ 2)^n)/(n - 1/2) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (1:ℝ)*n-1/2 ≠ 0 := by linarith
  unfold moment mass weight
  rw [show (2:ℝ)/((4:ℕ):ℝ) = 1/2 by norm_num,
    Five.moment_eq ht h (Five.before le_rfl),sub_self,sub_zero,
    show decay 0 = 1 by simp [decay],decay_drop ht,one_pow,mul_one,mul_zero,
    Real.exp_zero,one_mul,one_mul]

end
end VortexM2.Fourth
