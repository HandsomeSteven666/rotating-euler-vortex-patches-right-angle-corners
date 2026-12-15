import VortexM2.RimNumbers

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem cap_cosh (h : |x| ≤ a) (ha : Real.cosh a ≤ b) : Real.cosh x ≤ b :=
  (Real.cosh_le_cosh.mpr (h.trans (le_abs_self _))).trans ha

theorem cosh1 (h : |x| ≤ 1/5) : Real.cosh x ≤ 103/100 :=
  cap_cosh h (by linarith only [(cosh_bounds (by norm_num) exp1).1.2])

theorem cosh2 (h : |x| ≤ 2/5) : Real.cosh x ≤ 109/100 :=
  cap_cosh h (by linarith only [(cosh_bounds (by norm_num) exp2).1.2])

theorem cosh3 (h : |x| ≤ low) : Real.cosh x ≤ 31/25 :=
  cap_cosh h (by unfold low;linarith only [(cosh_bounds (by norm_num) exp3).1.2])

theorem cosh4 (h : |x| ≤ 4/3) : Real.cosh x ≤ 203/100 :=
  cap_cosh h (by linarith only [(cosh_bounds (by norm_num) exp4).1.2])

theorem cosh5 (h : |x| ≤ roof) : Real.cosh x ≤ 28/5 :=
  cap_cosh h (by unfold roof;linarith only [(cosh_bounds (by norm_num) exp5).1.2])

theorem back (h : 2/5 ≤ x) : 27/25 ≤ Real.cosh x := by
  have hl := Real.cosh_le_cosh.mpr (show |(2/5:ℝ)| ≤ |x| by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2/5)];exact h.trans (le_abs_self _))
  linarith only [hl,(cosh_bounds (by norm_num) exp2).1.1]

theorem farther (h : 4/3 ≤ x) : 2 ≤ Real.cosh x := by
  have hl := Real.cosh_le_cosh.mpr (show |(4/3:ℝ)| ≤ |x| by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4/3)];exact h.trans (le_abs_self _))
  linarith only [hl,(cosh_bounds (by norm_num) exp4).1.1]

theorem quadratic (hx : 0 ≤ x) : x^2/2 ≤ Real.cosh x-1 := by
  have h := Real.cosh_two_mul (x/2)
  rw [mul_div_cancel₀ x (two_ne_zero' ℝ)] at h
  have hp : 0 ≤ x/2 := by positivity
  linarith only [h,Real.cosh_sq_sub_sinh_sq (x/2),
    pow_le_pow_left₀ hp (Real.self_le_sinh_iff.mpr hp) 2]

end
end VortexM2.Rim
