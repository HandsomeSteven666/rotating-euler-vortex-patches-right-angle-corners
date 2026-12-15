import VortexM2.FastQCompare
import VortexM2.FastQBias

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

open Fine (scale scale_pos)
variable {u' : ℕ}

theorem fold_error (c : List ℕ) (hx : x = (u':ℝ) / scale) (hm : x ∈ Icc (0:ℝ) (3/5)) :
    |val (weights c) x - ((fold u' (offset u') c:ℝ) - offset u')| ≤ 5 := by
  induction c with
  | nil => simp [weights,fold,val]
  | cons j c ih =>
    have ht := mul_le_mul ((abs_of_nonneg hm.1).trans_le hm.2) ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    have hb := bias_error hx hm
    have he := multiply_error (fold u' (offset u') c) hx
    rw [weights,val,fold,Nat.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    rw [abs_le] at ht he hb ⊢
    constructor <;> linarith only [ht,he,hb]

theorem kernel_error (ha : Atlas.test A = true) (ht : test A c = true)
    (hx : (n:ℝ) / scale ∈ Ioc (0:ℝ) (1/80)) :
    |(unit:ℝ) * mellinQ (Hol.source A) ((n:ℝ)/scale) -
      ((fold (48*n) (offset (48*n)) c:ℝ) - offset (48*n))| ≤ 8 := by
  have hm : 48*((n:ℝ) / scale) ∈ Icc (0:ℝ) (3/5) := by
    constructor <;> linarith only [hx.1,hx.2]
  exact (abs_sub_le _ _ _).trans ((add_le_add (spec ha ht hx)
    (fold_error c (base_cast n).symm hm)).trans (by norm_num))

theorem sub_error {u v : ℕ} (hx : 0 ≤ x) (hh : |x - ((u:ℝ)-v)| ≤ 8) :
    |x - ((u-v:ℕ):ℝ)| ≤ 8 := by
  rcases le_total v u with h|h
  · rwa [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,sub_zero,abs_of_nonneg hx]
    have ht : (u:ℝ) ≤ v := by exact_mod_cast h
    linarith only [ht,(abs_le.mp hh).2]

end
end VortexM2.FastQ
