import VortexM2.RationalLogTaylor

open Finset Set
namespace VortexM2

def expTaylorRat (q : ℚ) (n : ℕ) : ℚ :=
  (Finset.range n).sum fun i => q^i/(i.factorial:ℚ)

theorem rational_exp_taylor_error {q : ℚ} (hq : |(q:ℝ)|≤1) (n : ℕ) :
    |Real.exp (q:ℝ)-(expTaylorRat q (n+1):ℝ)|≤ 2/((n+1).factorial:ℝ) := by
  have H := Real.exp_approx_end n (n+1) (q:ℝ) rfl hq
  simp only [Real.expNear,mul_zero,add_zero] at H
  unfold expTaylorRat
  push_cast
  refine H.trans ?_
  have hp := pow_le_pow_left₀ (abs_nonneg _) hq (n+1)
  rw [one_pow] at hp
  have hdiv : (((n:ℝ)+1)+1)/((n:ℝ)+1)≤2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  push_cast at H
  have hpos : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ (1/((n+1).factorial:ℝ))*2 := by
      rw [Nat.cast_add,Nat.cast_one]
      apply mul_le_mul _ hdiv (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right hp hpos.le
    _ = _ := by ring

#print axioms rational_exp_taylor_error
end VortexM2
