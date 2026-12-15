import VortexM2.LimitRanges

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def Tests (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ i : Fin 34, ∀ u ∈ Icc (1:ℝ) 2,
    let d := Real.pi/(2^i.val*u)
    (2:ℝ)^(-32:ℤ) < d → ∃ r p a b, Pivot.Check m F (C d) d z r p a b

theorem tests_iff (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (z : ℝ) :
    Tests m F C z ↔ Pivot.Tests m F C z := by
  constructor
  · intro h d hd
    have hx := Span.outer_phase hd
    have ha : Real.pi/d ∈ Icc 1 ((2:ℝ)^34) := by
      refine ⟨(one_le_div hx.1).mpr hx.2,?_⟩
      rw [div_le_iff₀ hx.1]
      have hu := hd.1
      norm_num at hu
      linarith only [hu,Real.pi_lt_four]
    obtain ⟨i,u,hu,he⟩ := dyadic 34 ha (by decide)
    have hh := h i u hu
    dsimp only at hh
    rw [← he,div_div_eq_mul_div,mul_comm Real.pi,mul_div_cancel_right₀ _ Real.pi_pos.ne'] at hh
    exact hh hd.1
  intro h i u hu
  dsimp only
  intro hd
  exact h _ ⟨hd,div_le_self Real.pi_pos.le (angle_ge i.val hu)⟩

end
end VortexM2.Limit
