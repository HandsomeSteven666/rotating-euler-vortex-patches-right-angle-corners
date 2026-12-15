import VortexM2.FineMoment

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem exact_mem (i : Fin 32) : gauss32Node i ∈ Icc (0:ℝ) 1 :=
  ⟨(gauss32Node_interior i).1.le, (gauss32Node_interior i).2.le⟩

theorem unit_abs (h : x ∈ Icc (0:ℝ) 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg h.1]
  exact h.2

theorem power_error (hk : k < 32) (i : Fin 32) :
    |weight i * gauss32Node i ^ k - weight i * node i ^ k| ≤ 32 * (1 / scale) := by
  have hs := scale_pos
  have h := abs_prod_sub_prod_le_card (Finset.range k)
    (a := fun _ => gauss32Node i) (b := fun _ => node i)
    (fun _ _ => unit_abs (exact_mem i)) (fun _ _ => unit_abs (node_mem i))
    (fun _ _ => node_error i) (by positivity)
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at h
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul (unit_abs (weight_mem i)) h (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)

def delta (i : Fin 32) : ℝ := gauss32Weight i - weight i

theorem defect (hk : k < 32) :
    |∑ i : Fin 32, delta i * gauss32Node i ^ k| ≤ 2048 / scale := by
  have hp := scale_pos
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => power_error hk i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  simp only [delta, sub_mul, Finset.sum_sub_distrib, exactMoment hk]
  refine (abs_sub_le _ (∑ i : Fin 32, weight i * node i ^ k) _).trans ?_
  rw [abs_sub_comm (∑ i : Fin 32, weight i * node i ^ k)]
  refine (add_le_add (moment_error hk) h).trans ?_
  push_cast
  field_simp
  norm_num
  exact div_le_div_of_nonneg_right (by norm_num) hp.le

end
end VortexM2.Fine
