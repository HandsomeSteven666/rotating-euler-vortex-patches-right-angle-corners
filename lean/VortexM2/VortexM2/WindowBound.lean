import VortexM2.PrimitiveTrace

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem xlog (ha : |a| ≤ 3) (hx : |x| ≤ 4) :
    |x * Real.log (a^2+x^2)| ≤ 20 := by
  by_cases hz : x = 0
  · simp [hz]
  have hp := abs_pos.mpr hz
  have hn : x^2 ≤ a^2+x^2 := le_add_of_nonneg_left (sq_nonneg _)
  have hl := Real.log_le_log (sq_pos_of_ne_zero hz) hn
  rw [Real.log_pow,Nat.cast_ofNat,← Real.log_abs x] at hl
  have hs := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hs
  have hb := mul_le_mul_of_nonneg_left hs hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hb
  have hq : a^2+x^2 ≤ (2:ℝ)^5 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h1 h2
    linarith only [h1,h2]
  have hu := Real.log_le_log ((sq_pos_of_ne_zero hz).trans_le hn) hq
  rw [Real.log_pow] at hu
  push_cast at hu
  have he : Real.log (a^2+x^2) ≤ 5 := by linarith only [hu,Real.log_two_lt_d9]
  rw [abs_mul,← abs_of_nonneg (abs_nonneg x),← abs_mul,abs_le]
  constructor <;> linarith only [hp,hb,hx,mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_left he hp.le]

theorem anti (ha : |a| ≤ 3) (hx : |x| ≤ 4) : |logAnti a x| ≤ 40 := by
  have ht : |Real.arctan (x/a)| ≤ 2 := by
    rw [abs_le]
    have h1 := Real.arctan_lt_pi_div_two (-(x/a))
    rw [Real.arctan_neg] at h1
    constructor <;> linarith only [h1,Real.arctan_lt_pi_div_two (x/a),Real.pi_lt_four]
  have hh : |2*a*Real.arctan (x/a)| ≤ 12 := by
    rw [abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ha two_pos.le) ht (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  unfold logAnti
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hh).trans ?_)
  rw [abs_mul (2:ℝ),abs_of_pos (two_pos : (0:ℝ) < 2)]
  linarith only [xlog ha hx,hx]

end
end VortexM2.Window
