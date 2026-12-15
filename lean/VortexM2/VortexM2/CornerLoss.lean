import VortexM2.CornerCone

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

def budget (d y : ℝ) := 108/100*d*y + d^2/2

theorem sinh_bound (hy : 0 ≤ y) : Real.exp (-y)*Real.sinh y ≤ y := by
  have h := sinh_box_bound hy (le_of_eq (abs_of_nonneg hy))
  rw [abs_of_nonneg hy] at h
  have hb : Real.cosh y ≤ Real.exp y := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (show -y ≤ y by linarith)]
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_right hb hy)

theorem sinh_target (hd : d ∈ Zone) : Real.sinh (old d) ≤ 108/100*d := by
  have ht := (size (Arc.phase (inner hd))).1
  have h := sinh_box_bound ht (le_of_eq (abs_of_nonneg ht))
  rw [abs_of_nonneg ht] at h
  have hh : Real.cosh (old d) ≤ 1001/1000 := by
    linarith only [cost hd,pow_le_pow_left₀ hd.1.le (small hd) 2]
  linarith only [h,le_abs_self (Real.sinh (old d)),
    mul_le_mul hh (target hd).2 ht (by norm_num),hd.1]

/-- The angular cross terms cancel in the mean of the two denominators. -/
theorem shift (hd : d ∈ Zone) (hy : 0 ≤ y) (s : ℝ) :
    weight 2 y * (kernelN s y -
      (kernelDminus d (old d) s y + kernelDplus d (old d) s y)/2) ≤ budget d y := by
  have h : kernelN s y - (kernelDminus d (old d) s y + kernelDplus d (old d) s y)/2 ≤
      Real.sinh (old d)*Real.sinh y + d^2/2 := by
    unfold kernelN kernelDminus kernelDplus
    rw [Real.cosh_sub,Real.cos_add,Real.cos_sub]
    linarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh (old d))) (Real.cosh_pos y).le,
      mul_nonneg (show 0 ≤ 1+Real.cos s by linarith only [Real.neg_one_le_cos s])
        (sub_nonneg.mpr (Real.cos_le_one d)),one_sub_cos_le_quad d]
  have hw := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have he := mul_le_mul (sinh_target hd) (sinh_bound hy)
    (mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hy))
    (show 0 ≤ 108/100*d by linarith only [hd.1])
  unfold budget
  rw [weight_two]
  linarith only [he,mul_le_mul_of_nonneg_left h (Real.exp_pos (-y)).le,
    mul_le_mul_of_nonneg_right hw (sq_nonneg d)]

end
end VortexM2.Corner
