import VortexM2.CeilingGraph

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def pair (s d v : ℝ) := kernelN (s+d) v*kernelN (s-d) v
def gap (s : ℝ) := 1-Real.cos s

theorem formula (s d v : ℝ) :
    pair s d v = (gap s-gap d)^2 + 2*(Real.cosh v-1)*
      (gap s+gap d-gap s*gap d)+(Real.cosh v-1)^2 := by
  rw [pair,(Edge.product s d v).1,mul_pow (Real.sinh v),Real.sin_sq,Real.sinh_sq]
  unfold gap
  ring

theorem zero_pair (s d : ℝ) : pair s d 0 = (gap s-gap d)^2 := by
  simp [formula]

theorem radial (s v : ℝ) : kernelN s v = gap s + (Real.cosh v-1) := by
  unfold kernelN gap
  ring

theorem folded (h : 2*gap s ≤ gap d) (v : ℝ) :
    (kernelN s v)^2 ≤ pair s d v := by
  have ha : 0 ≤ gap d := sub_nonneg.mpr (Real.cos_le_one _)
  have hh : gap d ≤ 2 := by unfold gap; linarith only [Real.neg_one_le_cos d]
  have hv := sub_nonneg.mpr (Real.one_le_cosh v)
  rw [formula,radial]
  linarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg
    (mul_nonneg hv ha) (sub_nonneg.mpr (show gap s ≤ 1 by linarith only [hh,h]))]

theorem spread (h : gap d ≤ 2*gap s) (v : ℝ) :
    pair s d 0*(kernelN s v)^2 ≤ pair s d v*(kernelN s 0)^2 := by
  have hp : 0 ≤ gap s := sub_nonneg.mpr (Real.cos_le_one _)
  have ha : 0 ≤ gap d := sub_nonneg.mpr (Real.cos_le_one _)
  have hh : gap d ≤ 2 := by unfold gap; linarith only [Real.neg_one_le_cos d]
  have hs : gap s ≤ 2 := by unfold gap; linarith only [Real.neg_one_le_cos s]
  have hv := sub_nonneg.mpr (Real.one_le_cosh v)
  have h1 : gap d ≤ 3*gap s-(gap s)^2 := by
    rcases le_total (gap s) 1 with he|he
    · linarith only [h,mul_le_mul_of_nonneg_left he hp]
    linarith only [hh,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  have h2 : (gap s-gap d)^2 ≤ gap s*(gap s+gap d-gap s*gap d) := by
    linarith only [mul_le_mul_of_nonneg_right h1 ha]
  have h3 : (gap s-gap d)^2 ≤ (gap s)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h ha]
  rw [zero_pair,formula,radial,radial,Real.cosh_zero,sub_self,add_zero]
  linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg hp hv),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.cosh v-1))]

end
end VortexM2.Ceiling
