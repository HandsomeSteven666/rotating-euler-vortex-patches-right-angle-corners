import VortexM2.LogFitPerturb

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

def two := high scale 0
def basic (i : Fin 32) := high (Fine.xi i) 0

theorem two_error : |Real.log 2 - (two:ℝ) / scale| ≤ 6 / scale := by
  have h := high_error (k:=0) (by omega : scale ≤ 2*scale) (by simp [den])
  rw [show den 0 = scale by simp [den], div_self scale_pos.ne', one_add_one_eq_two] at h
  exact h

theorem basic_error (i : Fin 32) :
    |Real.log (1+gauss32Node i) - (basic i:ℝ) / scale| ≤ 8 / scale := by
  have hu : Fine.xi i ≤ scale := by have := start_le i; unfold start at this; omega
  have he := high_error (k:=0) (by omega : Fine.xi i ≤ 2*scale) (by simpa [den])
  rw [show den 0 = scale by simp [den]] at he
  apply log_perturb (y := 1+Fine.node i) (by linarith [(gauss32Node_interior i).1.le])
    (by linarith [(Fine.node_mem i).1]) _ he
  rw [add_sub_add_left_eq_sub]
  exact Fine.node_error i

theorem high_node (hk : 1 ≤ k) (i : Fin 32) :
    |Real.log (1+offset (gauss32Node i) k) -
      (high (start i) k:ℝ) / scale| ≤ 8 / scale := by
  have hm : start i ≤ den k := by
    refine (start_le i).trans ?_
    rw [den, mul_comm 2]
    exact Nat.mul_le_mul_left _ (le_self_pow₀ (by decide) (by omega))
  have ht := high_error (start_le i) hm
  rw [offset_eq] at ht
  have hu (x : ℝ) (hx : 0 ≤ x) : 1/2 ≤ 1+offset x k := by
    have : 0 ≤ offset x k := by unfold offset; positivity
    linarith
  refine log_perturb (hu _ (gauss32Node_interior i).1.le) (hu _ (Fine.node_mem i).1) ?_ ht
  rw [add_sub_add_left_eq_sub]
  exact offset_error i k

theorem low_node (hk : 2 ≤ k) (i : Fin 32) :
    |Real.log (1-offset (gauss32Node i) k) +
      (low (start i) k:ℝ) / scale| ≤ 8 / scale := by
  have hd : 4*scale ≤ den k := by
    rw [den, mul_comm 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have ht := low_error (k:=k) (start_le i) (by linarith only [hd,start_le i])
  rw [offset_eq, ← sub_neg_eq_add] at ht
  have hu (x : ℝ) (hx : x ≤ 1) : 1/2 ≤ 1-offset x k := by
    have hh : (4:ℝ) ≤ 2^k := by
      have h' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
      norm_num at h'
      exact h'
    have hh' : offset x k ≤ 1/2 := by
      rw [offset, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  rw [← sub_neg_eq_add]
  refine log_perturb (hu _ (gauss32Node_interior i).2.le) (hu _ (Fine.node_mem i).2) ?_ ht
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact offset_error i k

end
end VortexM2.LogFit
