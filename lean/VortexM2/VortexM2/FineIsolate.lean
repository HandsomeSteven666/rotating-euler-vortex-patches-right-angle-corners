import VortexM2.FineDefect

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

def mixed (s : Finset (Fin 32)) (k : ℕ) : ℝ :=
  ∑ i : Fin 32, delta i * gauss32Node i ^ k * ∏ j ∈ s, (gauss32Node i - gauss32Node j)

theorem mixed_step (s : Finset (Fin 32)) (hj : j ∉ s) (k : ℕ) :
    mixed (insert j s) k = mixed s (k + 1) - gauss32Node j * mixed s k := by
  unfold mixed
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_insert hj, pow_succ]
  ring

theorem mixed_bound (s : Finset (Fin 32)) (hk : k + s.card < 32) :
    |mixed s k| ≤ 2 ^ s.card * (2048 / scale) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [mixed] using defect (k := k) (by simpa using hk)
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_not_mem hj] at hk ⊢
    rw [mixed_step _ hj]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul (unit_abs (exact_mem j)) (ih (k := k) (by omega))
      (abs_nonneg _) zero_le_one
    refine (add_le_add (ih (k := k+1) (by omega)) h).trans_eq ?_
    rw [pow_succ]
    ring

def den (i : Fin 32) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (gauss32Node i - gauss32Node j)

theorem isolate (i : Fin 32) : |delta i| * |den i| ≤ 2^31 * (2048 / scale) := by
  have hc : (Finset.univ.erase i).card = 31 := by simp
  have h := mixed_bound (Finset.univ.erase i) (k := 0) (by rw [hc]; decide)
  rw [hc, mixed, Finset.sum_eq_single i] at h
  · simpa [den, abs_mul] using h
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          (sub_self (gauss32Node j)), mul_zero]
  · simp

end
end VortexM2.Fine
