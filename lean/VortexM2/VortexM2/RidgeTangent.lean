import VortexM2.RidgeRatio
import Mathlib.Data.Complex.ExponentialBounds

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem tangent (hx : 0 < x) (n : ℕ) :
    Real.log x ≤ n * Real.log 2 + x/2^n - 1 := by
  have hp := pow_pos (by norm_num : (0:ℝ)<2) n
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne',Real.log_pow] at hl
  linarith only [hl]

theorem log_cut (hx : 0 < x) {r : ℕ} (hr : x*L ≤ r) (n : ℕ) :
    2*U+2*32*693147 - (2*(1+(↑(r*unit/2^n):ℝ))+2*n*693148) ≤ -2*U*Real.log x := by
  have ha := tangent (mul_pos hx lp) n
  have hb : L = (2:ℝ)^32 := by norm_num [base]
  rw [Real.log_mul hx.ne' lp.ne',hb,Real.log_pow] at ha
  have hh := round_up r unit (q:=2^n) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  have hf := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hr (pow_pos (by norm_num : (0:ℝ)<2) n).le) up.le).trans hh
  have hg : U * Real.log 2 ≤ 693148 := by norm_num [unit];linarith only [Real.log_two_lt_d9]
  have ht : 693147 ≤ U * Real.log 2 := by norm_num [unit];linarith only [Real.log_two_gt_d9]
  rw [← hb,Nat.cast_ofNat] at ha
  have hn := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hu := mul_le_mul_of_nonneg_left ha up.le
  norm_num [unit,base] at hu hf ht hn ⊢
  linarith only [hu,hf,ht,hn]

theorem account (hx : 0 < x) {r : ℕ} (hr : x*L ≤ r) :
    2*U+2*32*693147 - (loss r:ℝ) ≤ -2*U*Real.log x := by
  rw [loss,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
  simp only [Nat.cast_ofNat]
  exact log_cut hx hr (cut r)

end
end VortexM2.Ridge
