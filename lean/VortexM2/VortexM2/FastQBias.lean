import VortexM2.FastQKernel
import VortexM2.LogFitHorner

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

open Fine (scale scale_pos)
variable {u' : ℕ}

theorem base_cast (u : ℕ) : (48*u:ℕ) / (scale:ℝ) = 48*((u:ℝ) / scale) := by
  push_cast
  rw [mul_div_assoc]

theorem bias_error (hx : x = (u':ℝ) / scale) (hm : x ∈ Icc (0:ℝ) (3/5)) :
    |(unit:ℝ) + x*offset u' - offset u'| ≤ 1 := by
  have hz : x < 1 := hm.2.trans_lt (by norm_num)
  have hu : u' < scale := by
    have he := (div_lt_iff₀ scale_pos).mp (hx ▸ hz : (u':ℝ)/scale < 1)
    rw [one_mul] at he
    exact_mod_cast he
  have he : (unit:ℝ)*scale / ((scale-u':ℕ):ℝ) = (unit:ℝ)/(1-x) := by
    rw [Nat.cast_sub hu.le,hx]
    have hs := scale_pos
    have hp : (u':ℝ) < scale := by exact_mod_cast hu
    rw [div_eq_div_iff (sub_pos.mpr hp).ne' (by rw [← hx];exact (sub_pos.mpr hz).ne')]
    field_simp
    ring
  have hh := LogFit.div_error (unit * scale) (Nat.sub_pos_of_lt hu)
  rw [Nat.cast_mul, he] at hh
  have ht := mul_le_mul hh (show |1-x| ≤ 1 by
    rw [abs_of_pos (sub_pos.mpr hz)]; linarith only [hm.1]) (abs_nonneg _) zero_le_one
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ (sub_pos.mpr hz).ne',one_mul] at ht
  unfold offset
  convert ht using 2
  ring

set_option exponentiation.threshold 512 in
theorem multiply_error (v : ℕ) (hx : x = (u':ℝ) / scale) :
    |x*(v:ℝ) - (((v*u') >>> 384 : ℕ):ℝ)| ≤ 1 := by
  have hh := LogFit.div_error (v*u') (by unfold scale; positivity : 0 < scale)
  rw [Nat.shiftRight_eq_div_pow,hx,mul_comm,← mul_div_assoc]
  rw [Nat.cast_mul] at hh
  exact hh

end
end VortexM2.FastQ
