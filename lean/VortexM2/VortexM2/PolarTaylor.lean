import VortexM2.LogFitApprox
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def term (x : ℝ) (n : ℕ) := (-1:ℝ)^n * x^(2*n+1) / ((2*n+1:ℕ):ℝ)

theorem partial_eq (x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, term x i = x * oddSum (-(x^2)) n 0 := by
  rw [oddSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, pow_succ, pow_mul, neg_pow]
  push_cast
  ring

theorem major (hx : x ∈ Icc (0:ℝ) (1/256)) (n i : ℕ) :
    ‖term x (i+n)‖ ≤ x^(2*n) * (1/2:ℝ)^i := by
  have ht : (0:ℝ) ≤ x := hx.1
  have hh : x^2 ≤ 1/2 := (pow_le_pow_left₀ ht hx.2 2).trans (by norm_num)
  rw [term,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_nonneg ht,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (div_le_self (by positivity) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (i+n)])).trans ?_
  rw [pow_succ, Nat.mul_add,pow_add,mul_comm (x^(2*i)),pow_mul x 2 i]
  exact (mul_le_of_le_one_right (by positivity) (hx.2.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hh i) (by positivity))

theorem remainder (hx : x ∈ Icc (0:ℝ) (1/256)) (n : ℕ) :
    |Real.arctan x - x * oddSum (-(x^2)) n 0| ≤ 2 * x^(2*n) := by
  have hs : HasSum (term x) (Real.arctan x) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2.trans_lt (by norm_num))
  have hh := (hasSum_nat_add_iff' n).mpr hs
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (x^(2*n))
  rw [← partial_eq, ← Real.norm_eq_abs]
  exact (hh.norm_le_of_bounded ht (major hx n)).trans_eq (by ring)

end
end VortexM2.Polar
