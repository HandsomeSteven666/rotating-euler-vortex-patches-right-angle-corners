import VortexM2.PolarRaw

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}

theorem signed_error (ha : A ≠ 0)
    (ht : A.natAbs*A.natAbs + X.natAbs*X.natAbs < 2^4096) :
    |raw A X - (signed A X:ℝ)/scale| ≤ (|(X:ℝ)| + 2*|(A:ℝ)|) * (1/2^212) := by
  have h := atom_error (Int.natAbs_pos.mpr ha) ht
  rw [Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs,raw_abs] at h
  rw [signed]
  split_ifs with hx
  · have hm : (X:ℝ) ≤ 0 := by exact_mod_cast hx.le
    rw [abs_of_nonpos hm,raw_neg] at h
    rw [Int.cast_neg, neg_div, abs_of_nonpos hm, ← abs_neg (raw A X - _), neg_sub]
    rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
    exact h
  · have hm : 0 ≤ (X:ℝ) := by exact_mod_cast le_of_not_gt hx
    rw [abs_of_nonneg hm] at h ⊢
    exact h

end
end VortexM2.Polar
