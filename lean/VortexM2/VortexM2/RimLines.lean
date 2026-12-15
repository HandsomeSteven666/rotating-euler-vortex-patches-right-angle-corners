import VortexM2.RimKernel
import VortexM2.RimSpan

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem lower_line (hp : 0 < a) (hl : p ≤ Real.log a) (hu : q ≤ Real.log (a+1))
    (hx : x ∈ Icc 0 1) : p + (q-p)*x ≤ Real.log (a+x) := by
  linarith only [Arch.chord_log hp hx le_rfl,mul_le_mul_of_nonneg_left hl
    (sub_nonneg.mpr hx.2),mul_le_mul_of_nonneg_left hu hx.1]

theorem reciprocal (hp : 0 < a) : 1 - 1/a ≤ Real.log a := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith only [h]

theorem line1 (hx : x ∈ Icc 0 1) :
    -(1/9) + (63/100 - -(1/9))*x ≤ Real.log (9/10+x) := by
  have h : Real.exp (63/100) ∈ Icc (18/10) (19/10) := by
    simpa using Arch.exp_bounds (arg := 63/100) (l := 18/10) (h := 19/10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact lower_line (by norm_num) (by linarith [reciprocal (a := 9/10) (by norm_num)])
    ((Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [h.2])) hx

theorem line2 (hx : x ∈ Icc 0 1) :
    -(1/49) + (2/3 - -(1/49))*x ≤ Real.log (49/50+x) :=
  lower_line (by norm_num) (by linarith [reciprocal (a := 49/50) (by norm_num)])
    ((Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp3.2])) hx

theorem tangents (ha : 0 < a) (h : a ≤ 31/25-x) (hb : 0 < b) (k : b ≤ 28/5+x) :
    Real.log a + Real.log b ≤ 11/5 - (37/28)*x := by
  have hp : Real.log (2/3) ≤ -(2/5) := by
    rw [Real.log_le_iff_le_exp (by norm_num),Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith only [exp2.2]
  have hq : Real.log (28/5) ≤ 87/50 := by
    have hh : Real.exp (87/50) ∈ Icc (28/5) 6 := by
      simpa using Arch.exp_bounds (arg := 87/50) (l := 28/5) (h := 6)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hh.1
  linarith only [hp,hq,Arch.log_line ha (by norm_num : (0:ℝ) < 2/3),
    Arch.log_line hb (by norm_num : (0:ℝ) < 28/5),h,k]

end
end VortexM2.Rim
