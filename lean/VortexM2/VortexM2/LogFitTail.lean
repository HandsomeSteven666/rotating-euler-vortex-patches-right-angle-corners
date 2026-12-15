import VortexM2.LogFitSeries

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}

theorem log_tail (hx : x ∈ Icc (0:ℝ) (1/3)) (n : ℕ) :
    |Real.log ((1+x)/(1-x)) - 2*x*oddSum (x^2) n 0| ≤ x^(2*n) := by
  have hu : |x| < 1 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have ht : |-x| < 1 := by rwa [abs_neg]
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := by linarith [hx.2]
  have ha := Real.abs_log_sub_add_sum_range_le hu (2*n)
  have hb := Real.abs_log_sub_add_sum_range_le ht (2*n)
  rw [abs_neg, abs_of_nonneg hx.1, sub_neg_eq_add] at hb
  rw [abs_of_nonneg hx.1] at ha
  rw [Real.log_div hp.ne' hm.ne', ← odd_part,
    show Real.log (1+x) - Real.log (1-x) - (partialSum x (2*n) - partialSum (-x) (2*n)) =
      (partialSum (-x) (2*n) + Real.log (1+x)) - (partialSum x (2*n) + Real.log (1-x))
      by ring]
  refine (abs_sub _ _).trans ((add_le_add hb ha).trans ?_)
  rw [← add_div, div_le_iff₀ hm, pow_succ, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx.2]) (pow_nonneg hx.1 _)

end
end VortexM2.LogFit
