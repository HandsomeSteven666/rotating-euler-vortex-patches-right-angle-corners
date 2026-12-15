import VortexM2.LogFitMatch

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

theorem read_zero (i : Fin 32) : read 0 i = basic i :=
  correct ⟨0, by decide⟩ i

theorem read_high (h : 1 ≤ k) (hk : k ≤ 48) (i : Fin 32) :
    read k i = high (start i) k := by
  have he : read k i = slow k i := correct ⟨k, by omega⟩ i
  rw [he, slow, if_neg (by omega), if_pos hk]

theorem read_low (h : 2 ≤ k) (hk : k ≤ 48) (i : Fin 32) :
    read (47+k) i = low (start i) k := by
  have he : read (47+k) i = slow (47+k) i := correct ⟨47+k, by omega⟩ i
  rw [he, slow, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

def powerLog (e : ℤ) (i : Fin 32) : ℤ := e * logTwo + read 0 i

theorem power_error {e : ℤ} (he : |e| ≤ 60) (i : Fin 32) :
    |Real.log ((2:ℝ)^e * (1+gauss32Node i)) - (powerLog e i:ℝ)/scale| ≤ 368 / scale := by
  have hp := (gauss32Node_interior i).1
  have ha : |(e:ℝ)| ≤ 60 := by exact_mod_cast he
  have h := mul_le_mul ha two_error (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  have hh := (abs_add_le _ _).trans (add_le_add h (basic_error i))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, powerLog, logTwo_eq, read_zero]
  push_cast
  convert hh using 1 <;> ring_nf

end
end VortexM2.LogFit
