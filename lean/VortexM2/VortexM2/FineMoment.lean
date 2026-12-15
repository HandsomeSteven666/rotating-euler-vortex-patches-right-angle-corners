import VortexM2.FineNode

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem exactMoment (hk : k < 32) :
    (∑ i : Fin 32, gauss32Weight i * gauss32Node i ^ k) = 1 / ((k:ℝ) + 1) := by
  have h := gauss32_exact_polynomial (p := (X : ℝ[X]) ^ k) (by
    rw [natDegree_X_pow]
    omega)
  simp only [eval_pow, eval_X, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero] at h
  exact h.symm

theorem realMoment (k : ℕ) :
    (∑ i : Fin 32, weight i * node i ^ k) = (moment k : ℝ) / (scale : ℝ)^(k+1) := by
  unfold moment weight node
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_div_comm, pow_succ']

theorem moment_error (hk : k < 32) :
    |1 / ((k:ℝ) + 1) - ∑ i : Fin 32, weight i * node i ^ k| ≤ 64 / scale := by
  rw [realMoment]
  have hp := scale_pos
  have hs : (0:ℝ) < (scale:ℝ) ^ (k+1) := by positivity
  have ht : (0:ℝ) < k+1 := by positivity
  have h := momentCheck ⟨k,hk⟩
  have hl : ((k:ℝ)+1) * moment k ≤ (scale:ℝ)^(k+1) := by exact_mod_cast h.1
  have hu : (scale:ℝ)^(k+1) ≤ ((k:ℝ)+1) * ((moment k:ℝ) + 64 * (scale:ℝ)^k) := by
    exact_mod_cast h.2
  have lo : (moment k:ℝ) / (scale:ℝ)^(k+1) ≤ 1 / ((k:ℝ) + 1) := by
    rw [div_le_div_iff₀ hs ht, one_mul, mul_comm]
    exact hl
  rw [abs_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add, ←
    mul_div_mul_right (64:ℝ) (scale:ℝ) (pow_ne_zero k hp.ne'), ← pow_succ',
    ← add_div, div_le_div_iff₀ ht hs, one_mul, mul_comm, add_comm (64 * (scale:ℝ)^k)]
  exact hu

end
end VortexM2.Fine
