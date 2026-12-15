import VortexM2.FineDouble

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem arg_strict : StrictMono arg := by
  intro a b h
  have ht : (a : ℝ) < b := by exact_mod_cast h
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ht scale_pos)
    (by norm_num)) _

theorem arg_mem (v : ℕ) (hv : 127 * v ≤ scale) : arg v ∈ Icc (-1:ℝ) 1 := by
  have ht : 127 * (v:ℝ) ≤ scale := by exact_mod_cast hv
  have hu : (v:ℝ) / scale ≤ 1/127 := by
    rw [div_le_div_iff₀ scale_pos (by norm_num)]
    linarith
  unfold arg
  have hl : 0 ≤ (v:ℝ) / scale := by positivity
  constructor <;> linarith only [hl,hu]

theorem angle_index (hx : x ∈ Icc (-1:ℝ) 1) (h : trig x = 0) :
    ∃ j : Fin 176, x = RootGrid.node 176 j := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hp := Real.pi_pos
  have hl : 0 ≤ (2*(k:ℝ)+1)*Real.pi := by
    linarith only [Real.arccos_nonneg x, hk]
  have hu : (2*(k:ℝ)+1)*Real.pi ≤ 352*Real.pi := by
    linarith only [Real.arccos_le_pi x, hk]
  have h₀ : (0:ℤ) ≤ 2*k+1 := by
    exact_mod_cast nonneg_of_mul_nonneg_left hl hp
  have h₁ : 2*k+1 ≤ (352:ℤ) := by
    exact_mod_cast le_of_mul_le_mul_right hu hp
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have he : Real.arccos x = RootGrid.theta 176 k.toNat := by
    unfold RootGrid.theta
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    norm_num
    linarith only [hk]
  change x = Real.cos (RootGrid.theta 176 k.toNat)
  rw [← he, Real.cos_arccos hx.1 hx.2]

end
end VortexM2.Fine
