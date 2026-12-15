import VortexM2.FineNode

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}

def oddSum (x : ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x^i / (2*((k:ℝ)+i)+1)

theorem odd_zero (x : ℝ) (k : ℕ) : oddSum x 0 k = 0 := by simp [oddSum]

theorem odd_step (x : ℝ) (n k : ℕ) :
    oddSum x (n+1) k = 1/(2*(k:ℝ)+1) + oddSum x n (k+1)*x := by
  unfold oddSum
  rw [Finset.sum_range_succ', Finset.sum_mul, add_comm]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, pow_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, div_mul_eq_mul_div, add_assoc, add_comm (1:ℝ) (i:ℝ)]

def partialSum (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x^(i+1) / ((i:ℝ)+1)

theorem odd_part (x : ℝ) (n : ℕ) :
    partialSum x (2*n) - partialSum (-x) (2*n) = 2*x*oddSum (x^2) n 0 := by
  unfold partialSum oddSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2*n),
      Finset.sum_range_succ _ (2*n+1), Finset.sum_range_succ _ (2*n),
      Finset.sum_range_succ]
    simp only [Nat.cast_zero, zero_add] at ih ⊢
    rw [pow_succ x (2*n+1), pow_succ (-x) (2*n+1), pow_succ x (2*n), pow_succ (-x) (2*n),
      pow_mul, pow_mul, neg_sq]
    push_cast
    rw [mul_add (2*x), ← ih]
    ring

end
end VortexM2.LogFit
