import VortexM2.FlowPoint
import VortexM2.WedgeKernel
import VortexM2.ContactTail
import VortexM2.HeightShift
import VortexM2.M2Tail

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem tiny (hd : d ∈ Cell.Tiny) : d ≤ 1/1000000 := by
  apply hd.2.trans
  rw [show (-20:ℝ) = -10 + -10 by norm_num,Real.exp_add]
  nlinarith [Real.exp_pos (-10),exp_neg_ten_lt_inv_20000]

theorem exp1 : 27/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

theorem cosh_sq (hz : 0 ≤ z) :
    4*(Real.cosh z - 1) ≤ z^2 * (Real.cosh z + 1) := by
  have hx : 0 ≤ z/2 := by linarith
  have he := sinh_box_bound hx (le_of_eq (abs_of_nonneg hx))
  rw [abs_of_nonneg hx] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hs
  have hu : Real.cosh z = 2 * Real.cosh (z/2)^2 - 1 := by
    have h := Real.cosh_two_mul (z/2)
    rw [mul_div_cancel₀ z (two_ne_zero' ℝ)] at h
    linarith only [h,Real.cosh_sq_sub_sinh_sq (z/2)]
  rw [hu]
  linarith only [hs, Real.cosh_sq_sub_sinh_sq (z/2)]

theorem cosh_small (hz : z ∈ Icc 0 (1/50)) :
    Real.cosh z - 1 ≤ 501/1000*z^2 := by
  have h : z^2 ≤ 1/2500 := by nlinarith [hz.1,hz.2]
  linarith only [cosh_sq hz.1,mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (Real.one_le_cosh z)),sq_nonneg z]

theorem cosh_medium (hz : z ∈ Icc 0 (14/25)) :
    Real.cosh z - 1 ≤ 55/100*z^2 := by
  have h : z^2 ≤ 1/3 := by nlinarith [hz.1,hz.2]
  linarith only [cosh_sq hz.1,mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (Real.one_le_cosh z)),sq_nonneg z]

theorem cos_small (hs : s ∈ Ioc 0 (1/100)) :
    499/1000*s^2 ≤ 1 - Real.cos s := by
  have hp := hs.1
  have hu : s^2 ≤ 1/10000 := by nlinarith [hs.2]
  have he : 4999/10000*s ≤ Real.sin (s/2) := by
    linarith only [sin_cubic_lower (half_pos hp).le,mul_le_mul_of_nonneg_right hu hp.le,hp]
  have h := pow_le_pow_left₀ (by positivity) he 2
  rw [show s = 2*(s/2) by ring,Real.cos_two_mul]
  linarith only [h,Real.sin_sq_add_cos_sq (s/2),sq_nonneg s]

end
end VortexM2.Tip
