import VortexM2.ProbeConvex

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Barrier

def multiplier (flag : Bool) (r : ℝ) := if flag then r/(r-1) else 1

def ratio (flag : Bool) (y : ℝ) := (1+Real.exp y^2/Real.exp 3)*
  multiplier flag (Real.exp (roof-y))^2

theorem mult_bounds (flag : Bool) (hr : 1 < r) :
    1 ≤ multiplier flag r ∧ multiplier flag r ≤ r/(r-1) := by
  have h := (one_le_div (sub_pos.mpr hr)).mpr (show r-1 ≤ r by linarith)
  cases flag <;> simp [multiplier,h]

theorem ratio_low (flag : Bool) (hy : y < roof) : 1 ≤ ratio flag y := by
  have h := (mult_bounds flag (Real.one_lt_exp_iff.mpr (sub_pos.mpr hy))).1
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (one_le_pow₀ h)

theorem log_id (flag : Bool) (hy : y < roof) :
    price flag y = Real.log (ratio flag y) - 2*shift*(Real.exp y/(1+Real.exp y)) := by
  have h := Arch.C_log y level
  rw [show Real.exp (2*y)*Real.exp (-level)^2 = Real.exp y^2/Real.exp 3 by
    rw [two_mul,Real.exp_add,Real.exp_neg,pow_two,pow_two,← mul_inv,
      show Real.exp level*Real.exp level = Real.exp 3 by rw [← Real.exp_add]; norm_num [level],
      div_eq_mul_inv]] at h
  have hm := zero_lt_one.trans_le (mult_bounds flag
    (Real.one_lt_exp_iff.mpr (sub_pos.mpr hy))).1
  rw [price,h,U_form,show 1-1/(1+Real.exp y) = Real.exp y/(1+Real.exp y) by field_simp,
    ratio,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  cases flag
  · simp only [multiplier,Bool.false_eq_true,if_false,Real.log_one]
    ring
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hy))
  simp only [multiplier,if_true]
  rw [Panels.Nz,Real.log_div (by positivity) (by positivity),
    Real.log_div (Real.exp_pos _).ne' he.ne',Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  push_cast
  ring

theorem ratio_high (flag : Bool) (hy : y < roof) : ratio flag y ≤ (Panels.ratio roof y)^2 := by
  have h := mult_bounds flag (Real.one_lt_exp_iff.mpr (sub_pos.mpr hy))
  rw [ratio,Panels.ratio,mul_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 2)
    (sq_nonneg _) (by positivity)
  have hh := div_le_self (sq_nonneg (Real.exp y)) (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 3))
  linarith only [hh,Real.exp_pos y]

end
end VortexM2.Probe
