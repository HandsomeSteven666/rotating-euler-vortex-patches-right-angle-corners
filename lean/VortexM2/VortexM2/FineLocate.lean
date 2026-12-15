import VortexM2.FineAngle

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

def bin (i : Fin 176) : Set ℝ := Icc (arg (zi i)) (arg (zi i + 1))

theorem locate (i : Fin 176) : ∃ j : Fin 176, RootGrid.node 176 j ∈ bin i := by
  obtain ⟨_, hmax, _, hsign⟩ := gridCheck i
  have hl := arg_mem (zi i) (by omega)
  have hu := arg_mem (zi i + 1) hmax.le
  have ha : arg (zi i) ≤ arg (zi i + 1) := (arg_strict (Nat.lt_succ_self _)).le
  have he : (poly176 (zi i) : ℝ) * (poly176 (zi i+1) : ℝ) < 0 := by exact_mod_cast hsign
  rw [poly_cast _ hl, poly_cast _ hu, mul_mul_mul_comm] at he
  have hs := scale_pos
  have ht : trig (arg (zi i)) * trig (arg (zi i + 1)) < 0 :=
    neg_of_mul_neg_left he (by positivity)
  have hc : Continuous trig :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos)
  have hb : (0:ℝ) ∈ trig '' bin i := by
    rcases mul_neg_iff.mp ht with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact intermediate_value_Icc' ha hc.continuousOn ⟨h'.le,h.le⟩
    · exact intermediate_value_Icc ha hc.continuousOn ⟨h.le,h'.le⟩
  obtain ⟨y, hy, hz⟩ := hb
  obtain ⟨j, rfl⟩ := angle_index ⟨hl.1.trans hy.1, hy.2.trans hu.2⟩ hz
  exact ⟨j, hy⟩

theorem separated {a b : ℕ} (hab : a < b) (hb : b < 176) :
    zi b + 1 < zi a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs : zi (b+1) + 1 < zi b := (gridCheck ⟨b, by omega⟩).2.2.1
    by_cases h : a = b
    · rwa [h]
    · have := ih (by omega) (by omega)
      omega

end
end VortexM2.Fine
