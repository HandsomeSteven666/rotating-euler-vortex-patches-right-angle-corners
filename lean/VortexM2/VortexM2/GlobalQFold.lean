import VortexM2.FastQFold

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

open FastQ (fold)

def bias : ℕ := 2^1536
def offset (n : ℕ) := bias * scale / (scale - n)
def weights : List ℕ → Poly
  | [] => []
  | j::js => ((j:ℤ)-bias) :: weights js

theorem bias_error (hx : x = (n:ℝ) / scale) (hm : x ∈ Icc (0:ℝ) (1/2)) :
    |(bias:ℝ) + x*offset n - offset n| ≤ 1 := by
  have hz : x < 1 := hm.2.trans_lt (by norm_num)
  have hu : n < scale := by
    have he := (div_lt_iff₀ scale_pos).mp (hx ▸ hz : (n:ℝ)/scale < 1)
    rw [one_mul] at he
    exact_mod_cast he
  have he : (bias:ℝ)*scale / ((scale-n:ℕ):ℝ) = (bias:ℝ)/(1-x) := by
    rw [Nat.cast_sub hu.le,hx]
    have hs := scale_pos
    have hp : (n:ℝ) < scale := by exact_mod_cast hu
    rw [div_eq_div_iff (sub_pos.mpr hp).ne' (by rw [← hx];exact (sub_pos.mpr hz).ne')]
    field_simp
    ring
  have hh := LogFit.div_error (bias * scale) (Nat.sub_pos_of_lt hu)
  rw [Nat.cast_mul, he] at hh
  have ht := mul_le_mul hh (show |1-x| ≤ 1 by
    rw [abs_of_pos (sub_pos.mpr hz)]; linarith only [hm.1]) (abs_nonneg _) zero_le_one
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ (sub_pos.mpr hz).ne',one_mul] at ht
  unfold offset
  convert ht using 2
  ring


theorem fold_error (c : List ℕ) (hx : x = (n:ℝ) / scale) (hm : x ∈ Icc (0:ℝ) (1/2)) :
    |val (weights c) x - ((fold n (offset n) c:ℝ) - offset n)| ≤ 4 := by
  induction c with
  | nil => simp [weights,fold,val]
  | cons j c ih =>
    have ht := mul_le_mul ((abs_of_nonneg hm.1).trans_le hm.2) ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    have hb := bias_error hx hm
    have he := FastQ.multiply_error (fold n (offset n) c) hx
    rw [weights,val,fold,Nat.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    rw [abs_le] at ht he hb ⊢
    constructor <;> linarith only [ht,he,hb]

end
end VortexM2.GlobalQ
