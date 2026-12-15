import VortexM2.FineRoots

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem nested (i : Fin 32) :
    (gauss32Bracket i 0 : ℝ) ≤ node i ∧
    ((xi i : ℝ) + 1) / scale ≤ (gauss32Bracket i 1 : ℝ) := by
  obtain ⟨h, h', _⟩ := rootCheck i
  have hlo : (coarse i : ℝ) * 2^256 ≤ xi i := by exact_mod_cast h
  have hhi : (xi i : ℝ) + 1 ≤ ((coarse i : ℝ) + 1) * 2^256 := by exact_mod_cast h'
  unfold node gauss32Bracket
  push_cast
  have hs : (scale : ℝ) = 2^128 * 2^256 := by norm_num [scale]
  rw [hs]
  unfold coarse at hlo hhi
  rw [add_zero, mul_comm ((2:ℝ)^128)]
  simp only [← div_div]
  exact ⟨div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hlo) (by positivity),
    div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hhi) (by positivity)⟩

theorem node_bounds (i : Fin 32) :
    node i ≤ gauss32Node i ∧ gauss32Node i ≤ node i + 1 / scale := by
  let l := node i
  let r := ((xi i : ℝ) + 1) / scale
  have hs := scale_pos
  have hlr : l ≤ r := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le
  have ht : (value (xi i) : ℝ) * (value (xi i + 1) : ℝ) < 0 := by
    exact_mod_cast (rootCheck i).2.2.2
  rw [value_eq, value_eq, Nat.cast_add, Nat.cast_one, mul_mul_mul_comm] at ht
  have hp : gauss32Legendre l * gauss32Legendre r < 0 :=
    neg_of_mul_neg_left ht (by positivity)
  have hb : (0:ℝ) ∈ gauss32Legendre '' Icc l r := by
    rcases mul_neg_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Icc' hlr gauss32Legendre_continuous.continuousOn ⟨hb.le,ha.le⟩
    · exact intermediate_value_Icc hlr gauss32Legendre_continuous.continuousOn ⟨ha.le,hb.le⟩
  obtain ⟨t, hmem, ht⟩ := hb
  have he := identify i ht ((nested i).1.trans hmem.1) (hmem.2.trans (nested i).2)
  rw [← he, node, ← add_div]
  exact hmem

theorem node_error (i : Fin 32) : |gauss32Node i - node i| ≤ 1 / scale := by
  rw [abs_of_nonneg (sub_nonneg.mpr (node_bounds i).1)]
  exact sub_le_iff_le_add'.mpr (node_bounds i).2

theorem node_mem (i : Fin 32) : node i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold node; positivity, (node_bounds i).1.trans (gauss32Node_interior i).2.le⟩

theorem weight_mem (i : Fin 32) : weight i ∈ Icc (0:ℝ) 1 := by
  unfold weight
  refine ⟨by positivity, (div_le_iff₀ scale_pos).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (rootCheck i).2.2.1

end
end VortexM2.Fine
