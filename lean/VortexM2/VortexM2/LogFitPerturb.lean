import VortexM2.LogFitRatio

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

theorem log_upper (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (h : x-y ≤ 1 / scale) :
    Real.log x - Real.log y ≤ 2 / scale := by
  have h₀ : 0 < x := by linarith
  have h₁ : 0 < y := by linarith
  rw [← Real.log_div h₀.ne' h₁.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₀ h₁)).trans ?_
  rw [div_sub_one h₁.ne']
  refine (div_le_div_of_nonneg_right h h₁.le).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hy).trans_eq (by ring)

theorem log_perturb (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (h : |x-y| ≤ 1 / scale)
    (he : |Real.log y - p| ≤ 6 / scale) : |Real.log x - p| ≤ 8 / scale := by
  have h' := (abs_le.mp h)
  have hb : |Real.log x - Real.log y| ≤ 2 / scale :=
    abs_le.mpr ⟨by linarith only [log_upper hy hx (by linarith only [h'.1])],
      log_upper hx hy h'.2⟩
  exact (abs_sub_le _ (Real.log y) _).trans ((add_le_add hb he).trans_eq (by ring))

def start (i : Fin 32) : ℕ := scale + Fine.xi i
def offset (x : ℝ) (k : ℕ) := (1+x) / 2^k

theorem start_le (i : Fin 32) : start i ≤ 2*scale := by
  have h := (div_le_iff₀ scale_pos).mp (Fine.node_mem i).2
  rw [one_mul] at h
  have ht : Fine.xi i ≤ scale := by exact_mod_cast h
  unfold start
  omega

theorem offset_eq (i : Fin 32) (k : ℕ) :
    (start i:ℝ)/den k = offset (Fine.node i) k := by
  unfold start den offset Fine.node
  push_cast
  rw [← div_div, add_div, div_self scale_pos.ne']

theorem offset_error (i : Fin 32) (k : ℕ) :
    |offset (gauss32Node i) k - offset (Fine.node i) k| ≤ 1 / scale := by
  unfold offset
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (show (0:ℝ) < 2^k by positivity)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (Fine.node_error i)

end
end VortexM2.LogFit
