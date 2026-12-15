import VortexM2.FineIsolate

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem dist_unit (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

theorem den_lower (i : Fin 32) : 1 / 2^59 ≤ |den i| := by
  let s := Finset.univ.erase i
  let a (j : Fin 32) : ℝ := gauss32ApproxNode j
  have h := abs_prod_sub_prod_le_card s
    (a := fun j => a i - a j) (b := fun j => gauss32Node i - gauss32Node j)
    (δ := (2:ℝ)^(-128:ℤ) + (2:ℝ)^(-128:ℤ))
    (fun j _ => dist_unit (gauss32ApproxNode_mem i) (gauss32ApproxNode_mem j))
    (fun j _ => dist_unit (exact_mem i) (exact_mem j))
    (fun j _ => by
      rw [show a i - a j - (gauss32Node i - gauss32Node j) =
        (gauss32Node j - a j) - (gauss32Node i - a i) by ring]
      exact (abs_sub _ _).trans (add_le_add (gauss32Node_approx j) (gauss32Node_approx i)))
    (by positivity)
  have hc : s.card = 31 := by simp [s]
  rw [hc] at h
  have he := (abs_sub_abs_le_abs_sub _ _).trans h
  have hlo : (2:ℝ)^(-58:ℤ) ≤ |∏ j ∈ s, (a i - a j)| := gauss32ApproxDen_real i
  change 1 / 2^59 ≤ |∏ j ∈ s, (gauss32Node i - gauss32Node j)|
  norm_num at he hlo ⊢
  linarith only [he, hlo]

theorem weight_error (i : Fin 32) :
    |gauss32Weight i - weight i| ≤ 1 / 2^283 := by
  have h := (mul_le_mul_of_nonneg_left (den_lower i) (abs_nonneg (delta i))).trans
    (isolate i)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 / 2^59 by positivity)
  exact h.trans (by norm_num [scale])

theorem rule_inputs (i : Fin 32) :
    |gauss32Node i - (xi i : ℝ) / 2^384| ≤ 1 / 2^384 ∧
    |gauss32Weight i - (wi i : ℝ) / 2^384| ≤ 1 / 2^283 := by
  simpa only [node, weight, scale, Nat.cast_pow, Nat.cast_ofNat] using
    And.intro (node_error i) (weight_error i)

end
end VortexM2.Fine
