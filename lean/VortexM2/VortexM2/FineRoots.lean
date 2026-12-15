import VortexM2.FineCheck

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem scale_pos : (0 : ℝ) < scale := by unfold scale; positivity

def node (i : Fin 32) : ℝ := (xi i : ℝ) / scale
def weight (i : Fin 32) : ℝ := (wi i : ℝ) / scale

theorem value_eq (x : ℕ) :
    (value x : ℝ) = gauss32Legendre ((x : ℝ) / scale) * (scale : ℝ)^32 := by
  unfold value gauss32Legendre leg gauss32Coeffs
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have he : (scale : ℝ)^32 = (scale : ℝ)^n * (scale : ℝ)^(32 - n) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hn))]
  rw [he, div_pow]
  have hs := scale_pos
  field_simp
  ring

theorem roots_eq : gauss32P.roots.toFinset = Finset.univ.image gauss32Node := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr ((mem_roots gauss32P_monic.ne_zero).mpr
      (gauss32Node_root j))
  · rw [Finset.card_image_of_injective _ gauss32Node_strictMono.injective,
      Finset.card_univ, Fintype.card_fin, ← gauss32P_natDegree]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

theorem identify (i : Fin 32) (hx : gauss32Legendre x = 0)
    (hl : (gauss32Bracket i 0 : ℝ) ≤ x) (hu : x ≤ (gauss32Bracket i 1 : ℝ)) :
    x = gauss32Node i := by
  have hr : x ∈ gauss32P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots gauss32P_monic.ne_zero, IsRoot.def,
      gauss32P_eval, hx, zero_div]
  rw [roots_eq, Finset.mem_image] at hr
  obtain ⟨j, _, rfl⟩ := hr
  rcases lt_trichotomy i j with hij | hij | hij
  · have h : (gauss32Bracket i 1 : ℝ) < (gauss32Bracket j 0 : ℝ) := by
      exact_mod_cast gauss32_brackets_disjoint_rat i j hij
    exact ((hu.trans_lt h).not_le (gauss32Node_bracket j).1.le).elim
  · rw [hij]
  · have h : (gauss32Bracket j 1 : ℝ) < (gauss32Bracket i 0 : ℝ) := by
      exact_mod_cast gauss32_brackets_disjoint_rat j i hij
    exact ((h.trans_le hl).not_le (gauss32Node_bracket j).2.le).elim

end
end VortexM2.Fine
