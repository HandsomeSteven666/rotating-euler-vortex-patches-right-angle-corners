import VortexM2.AxisFrontIntegral

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

/-- The regular part of -log(1-z), after removing the linear term. -/
def rem (z : ℝ) := ∫ u in (0:ℝ)..1, u/(1-u*z)

theorem positive (hz : z < 1) (hu : u ∈ Icc (0:ℝ) 1) : 0 < 1-u*z :=
  sub_pos.mpr (by
    rcases hu.1.eq_or_lt with h|h
    · rw [← h,zero_mul];exact zero_lt_one
    exact (mul_lt_mul_of_pos_left hz h).trans_le (by rw [mul_one];exact hu.2))

theorem rem_int (hz : z < 1) : IntervalIntegrable (fun u => u/(1-u*z)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact continuousOn_id.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
    (fun _ hu => (positive hz hu).ne')

theorem rem_zero : rem 0 = 1/2 := by
  simp only [rem,mul_zero,sub_zero,div_one,integral_id]
  norm_num

theorem rem_mono (hy : y < 1) (h : x ≤ y) : rem x ≤ rem y := by
  apply intervalIntegral.integral_mono_on zero_le_one (rem_int (h.trans_lt hy)) (rem_int hy)
  intro u hu
  exact div_le_div_of_nonneg_left hu.1 (positive hy hu)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h hu.1) _)

theorem rem_nonneg (hz : z < 1) : 0 ≤ rem z :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hu => div_nonneg hu.1 (positive hz hu).le

theorem log_id (hz : z < 1) : -Real.log (1-z) = z + z^2*rem z := by
  let f := fun u : ℝ => -Real.log (1-u*z)-u*z
  have h (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt f (z^2*(u/(1-u*z))) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hp := positive hz hu
    have ht := (hasDerivAt_id' u).mul_const z
    convert (((ht.const_sub 1).log hp.ne').neg.sub ht) using 1
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h ((rem_int hz).const_mul (z^2))
  rw [intervalIntegral.integral_const_mul] at he
  simp only [f,one_mul,zero_mul,sub_zero,Real.log_one,neg_zero] at he
  unfold rem
  linarith only [he]

end
end VortexM2.Pivot
