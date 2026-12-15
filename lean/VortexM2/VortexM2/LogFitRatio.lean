import VortexM2.LogFitRate

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

def high (t k : ℕ) := approx t (2 * den k + t) (terms k)
def low (t k : ℕ) := approx t (2 * den k - t) (terms k)

theorem high_error (ha : a' ≤ 2 * scale) (hm : a' ≤ den k) :
    |Real.log (1 + (a':ℝ) / den k) - (high a' k:ℝ) / scale| ≤ 6 / scale := by
  have h := fit (a':=a') (b':=2 * den k + a') (k:=k) (by omega) (by omega) ha
  have hp : (0:ℝ) < den k := by exact_mod_cast den_pos k
  have he : (1 + (a':ℝ)/((2 * den k + a' : ℕ):ℝ))/(1 - (a':ℝ)/((2 * den k + a' : ℕ):ℝ)) =
      1 + (a':ℝ) / den k := by
    push_cast
    have ht : 0 < 1 - (a':ℝ)/(2 * den k + a') := by
      rw [sub_pos, div_lt_iff₀ (by positivity), one_mul]
      linarith
    rw [div_eq_iff ht.ne']
    field_simp
    ring
  rw [he] at h
  exact h

theorem low_error (ha : a' ≤ 2 * scale) (hm : 2 * a' ≤ den k) :
    |Real.log (1 - (a':ℝ) / den k) + (low a' k:ℝ) / scale| ≤ 6 / scale := by
  have h := fit (a':=a') (b':=2 * den k - a') (k:=k) (by omega) (by omega) ha
  have hp : (0:ℝ) < den k := by exact_mod_cast den_pos k
  have hu : 2 * (a':ℝ) ≤ den k := by exact_mod_cast hm
  have he : (1 + (a':ℝ)/((2 * den k - a' : ℕ):ℝ))/(1 - (a':ℝ)/((2 * den k - a' : ℕ):ℝ)) =
      (1 - (a':ℝ) / den k)⁻¹ := by
    rw [Nat.cast_sub (by omega : a' ≤ 2 * den k)]
    push_cast
    have hd : 0 < 2 * (den k:ℝ) - a' := by linarith
    have ht : 0 < 1 - (a':ℝ)/(2 * den k - a') := by
      rw [sub_pos, div_lt_iff₀ hd, one_mul]
      linarith
    have hs : 0 < 1 - (a':ℝ)/den k := by
      rw [sub_pos, div_lt_iff₀ hp, one_mul]
      linarith
    rw [div_eq_iff ht.ne', ← div_eq_inv_mul, eq_div_iff hs.ne']
    field_simp
    ring
  rw [he, Real.log_inv, sub_eq_add_neg, ← neg_add, abs_neg] at h
  exact h

end
end VortexM2.LogFit
