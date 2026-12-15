import VortexM2.CeilingUpper

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def avg (d t s y : ℝ) := Real.exp (-t) * (kernelDminus d t s y+kernelDplus d t s y)/2
def shift (d t s y : ℝ) :=
  (1-Real.exp (-t)*Real.cos d)*Real.cos s-(1-Real.exp (-t)^2)*Real.exp y/2

theorem shift_eq (d t s y : ℝ) : avg d t s y = kernelN s y + shift d t s y := by
  have h : Real.exp (-t)*Real.cosh (t-y) =
      Real.cosh y - (1-Real.exp (-t)^2)*Real.exp y/2 := by
    rw [Real.cosh_eq,Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,
      show -t+(t-y) = -y by ring,show -t + -(t-y) = -t+ -t+y by ring,
      Real.exp_add (-t + -t),Real.exp_add (-t) (-t)]
    ring
  unfold avg shift kernelDminus kernelDplus kernelN
  rw [Real.cos_sub,Real.cos_add]
  linarith only [h]

theorem shift_bound (ht : t ∈ Ioc 0 (2*d)) (hy : 0 ≤ y)
    (s : ℝ) : shift d t s y ≤ 5/2*(min d 1)^2 ∧
      (Real.pi/2 ≤ s → s ≤ Real.pi → shift d t s y ≤ 0) := by
  let w := Real.exp (-t)
  have hp : 0 < w := Real.exp_pos _
  have hh : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
  have hx : 0 ≤ 1-w*Real.cos d := sub_nonneg.mpr
    ((mul_le_of_le_one_right hp.le (Real.cos_le_one _)).trans hh)
  have he : 0 ≤ 1-w^2 := sub_nonneg.mpr (pow_le_one₀ hp.le hh)
  have h : shift d t s y ≤ (1-w)^2/2 + w*(1-Real.cos d) := by
    have hh' : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
    change (1-w*Real.cos d)*Real.cos s-(1-w^2)*Real.exp y/2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one s) hx,
      mul_le_mul_of_nonneg_left hh' he]
  constructor
  · rcases le_or_gt d 1 with hd'|hd'
    · rw [min_eq_left hd']
      have hu : 1-w ≤ 2*d := by
        unfold w
        linarith only [Real.add_one_le_exp (-t),ht.2]
      linarith only [h,pow_le_pow_left₀ (sub_nonneg.mpr hh) hu 2,one_sub_cos_le_quad d,
        mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one d)) hh]
    rw [min_eq_right hd'.le]
    linarith only [h,Real.neg_one_le_cos d,mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.cos_le_one d)) hh,pow_le_one₀ (sub_nonneg.mpr hh)
      (show 1-w ≤ 1 by linarith only [hp]) (n := 2)]
  intro ha hb
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hb ha
  rw [Real.cos_pi_div_two] at hc
  unfold shift
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx hc).trans
    (div_nonneg (mul_nonneg he (Real.exp_pos _).le) two_pos.le))

end
end VortexM2.Ceiling
