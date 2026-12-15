import VortexM2.FiveCorrection
import VortexM2.SixKernel

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def tilt (y : ℝ) := Real.sinh y / (kernelN Real.pi y)^2
abbrev delta : ℝ := 81/100

theorem U_tangent (hy : 0 < y) (s : ℝ) :
    delta * (kernelU Real.pi y + (1+Real.cos s)*tilt y) ≤ shift*kernelU s y := by
  have h : 1+Real.cos s ≤ kernelN Real.pi y-kernelN s y := by
    rw [kernelN,kernelN,Real.cos_pi]; linarith
  have he := Six.reciprocal (kernelN_angle_pos hy.ne' s) (Barrier.Npi _)
    (by linarith only [Real.neg_one_le_cos s] : 0 ≤ 1+Real.cos s) h
    (Real.sinh_nonneg_iff.mpr hy.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right shift_low (show 0 ≤ kernelU s y from
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy.le)
      (kernelN_angle_pos hy.ne' _).le)))
  apply mul_le_mul_of_nonneg_left _ (by norm_num [delta])
  rw [kernelU,kernelU,tilt]
  linarith only [he]

theorem rotate (d s y : ℝ) : pair d (Real.pi-s) y = logs (Real.pi-d) (level-y) s := by
  have h₁ : Real.cos (Real.pi-s-d) = Real.cos (s-(Real.pi-d)) := by
    rw [show Real.pi-s-d = -(s-(Real.pi-d)) by ring,Real.cos_neg]
  have h₂ : Real.cos (Real.pi-s+d) = Real.cos (s+(Real.pi-d)) := by
    rw [show Real.pi-s+d = Real.pi-(s-d) by ring,
      show s+(Real.pi-d) = (s-d)+Real.pi by ring,Real.cos_pi_sub,Real.cos_add_pi]
  simp only [pair,logs,kernelN,h₁,h₂]

theorem rotate_top (s y : ℝ) :
    Real.log (Real.cosh (roof-y)+Real.cos (Real.pi-s)) = logs 0 (roof-y) s := by
  simp only [logs,Real.cos_pi_sub,sub_zero,add_zero,kernelN,← sub_eq_add_neg]
  ring

def slab (x y s : ℝ) := (roof-level + logs x (level-y) s - logs 0 (roof-y) s)
  - delta * ((kernelU Real.pi y + tilt y) - Real.cos s * tilt y)

theorem slab_le (hy : 0 < y) (d s : ℝ) :
    raw d (Real.pi-s) y ≤ slab (Real.pi-d) y s := by
  rw [raw,rotate,rotate_top,slab]
  apply sub_le_sub_left
  have h := U_tangent hy (Real.pi-s)
  rw [Real.cos_pi_sub] at h
  linear_combination h

end
end VortexM2.Five
