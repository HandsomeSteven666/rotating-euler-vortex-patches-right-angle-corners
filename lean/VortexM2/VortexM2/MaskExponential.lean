import VortexM2.MaskCompare

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (val sum_val mul_val)

def approx (t : ℝ) := val profile (t/64-1)/(normal:ℝ)
def slope (t : ℝ) := val (gradient profile) (t/64-1)/64/(normal:ℝ)

set_option exponentiation.threshold 512 in
theorem large : (2:ℝ)^352 ≤ (normal:ℝ) := by exact_mod_cast normal_bound
theorem positive : (0:ℝ) < normal := lt_of_lt_of_le (by norm_num) large

theorem start : approx 0 = 1 := by
  rw [approx,zero_div,zero_sub,init]
  exact div_self positive.ne'

theorem slope_ok (t : ℝ) : HasDerivAt approx (slope t) t := by
  have hd : HasDerivAt (fun x : ℝ => x/64-1) (1/64) t :=
    ((hasDerivAt_id' t).div_const 64).sub_const 1
  have hh := ((gradient_deriv profile (t/64-1)).comp t hd).div_const (normal:ℝ)
  rw [mul_one_div] at hh
  exact hh

theorem small (ht : t ∈ Icc (0:ℝ) 128) :
    |slope t + approx t| ≤ 1/2^340 := by
  have hx : |t/64-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2]
  have he : slope t + approx t = val (difference profile) (t/64-1)/64/(normal:ℝ) := by
    rw [slope,approx,difference,sum_val,mul_val]
    push_cast
    ring
  rw [he,abs_div,abs_div,abs_of_pos positive,abs_of_pos (by norm_num : (0:ℝ) < 64),
    div_le_iff₀ positive]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left large (by norm_num : (0:ℝ) ≤ 1/2^340))
  linarith only [difference_bound hx]

theorem absolute (ht : t ∈ Icc (0:ℝ) 128) :
    |approx t-Real.exp (-t)| ≤ 1/2^340 :=
  comparison ht start slope_ok (fun _ => small) (by norm_num)

theorem growth (ht : t ≤ 128) : Real.exp t ≤ 2^192 := by
  refine (Real.exp_le_exp.mpr ht).trans ?_
  rw [show (128:ℝ) = (64:ℕ)*(2*1) by norm_num,Real.exp_nat_mul,
    show (2:ℝ)*1 = (2:ℕ)*1 by norm_num,Real.exp_nat_mul,
    show (192:ℕ) = 3*64 by decide,pow_mul]
  have hh : Real.exp 1 ≤ 14/5 := by linarith only [Real.exp_one_lt_d9]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans (by norm_num)) _

theorem relative (ht : t ∈ Icc (0:ℝ) 128) :
    |approx t-Real.exp (-t)| ≤ 1/2^148*Real.exp (-t) := by
  refine (absolute ht).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (growth ht.2) (by norm_num : (0:ℝ) ≤ 1/2^340)).trans
    (by norm_num)

end
end VortexM2.Mask
