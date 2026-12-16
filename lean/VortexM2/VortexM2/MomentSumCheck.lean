import VortexM2.MomentSumOffset
import VortexM2.FastQNumber

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open FastQ (reduced ten)
variable {H : Wall.Poly} {D : ℕ → ℤ} {d : ℕ} {z α β : ℤ}

def check (d : ℕ) (z α : ℤ) := decide (|ten*z-α*d| ≤ 5000*(d:ℤ))

def corrected (H : Wall.Poly) (z : ℤ) :=
  z + 400*(scale:ℤ)^2*offset H

def passes (m : ℕ) (H : Wall.Poly) (α β U V : ℤ) :=
  check (m*den) (2*U) α && check den (corrected H V) β

theorem den_pos : (0:ℝ) < den := by
  have hp := scale_pos
  rw [den]
  push_cast
  positivity

theorem precision (hd : (0:ℝ) < d) (hz : check d z α = true) :
    |(z:ℝ)/d - reduced α| ≤ 5000/10^16 := by
  rw [check,decide_eq_true_eq] at hz
  have he : |(ten:ℝ)*z-(α:ℝ)*d| ≤ 5000*(d:ℝ) := by exact_mod_cast hz
  have ht := FastQ.ten_pos
  rw [reduced,div_sub_div _ _ hd.ne' ht.ne',mul_comm (z:ℝ),mul_comm (d:ℝ) (α:ℝ),abs_div,
    abs_of_pos (mul_pos hd ht)]
  have hh := div_le_div_of_nonneg_right he (mul_pos hd ht).le
  rw [mul_comm (5000:ℝ),mul_div_mul_left _ _ hd.ne'] at hh
  rw [← show (ten:ℝ) = 10^16 by norm_num [FastQ.ten]]
  exact hh

theorem corrected_value (H : Wall.Poly) (z : ℤ) :
    value (corrected H z) = value z + (offset H:ℝ)/scale := by
  have hs := scale_pos
  rw [corrected,value_add,add_right_inj,value,den]
  push_cast
  field_simp
  ring

theorem first_cost (hc : Accurate (Moments.area m F) C)
    (hm : 2 ≤ m) (ht : check (m*den) (2*total C) α = true) :
    |Moments.fixedA m F - reduced α| ≤ 1/2^43 + 5000/10^16 := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hv := lt_of_lt_of_le two_pos hp
  have hd : (0:ℝ) < ((m*den:ℕ):ℝ) := by rw [Nat.cast_mul];exact mul_pos hv den_pos
  have h₁ := precision hd ht
  rw [Int.cast_mul,Int.cast_ofNat,Nat.cast_mul,mul_div_mul_comm] at h₁
  have hr : |Tail.rate m| ≤ 1 := by
    rw [Tail.rate,abs_of_pos (by positivity),div_le_iff₀ hv,one_mul]
    exact hp
  rw [Moments.fixedA]
  refine (abs_sub_le _ (Tail.rate m * value (total C)) _).trans (add_le_add ?_ h₁)
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (total_cost hc)

end
end VortexM2.MomentSum
