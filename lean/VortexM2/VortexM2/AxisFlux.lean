import VortexM2.AxisTarget

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem sinh_sin (s y : ℝ) : Real.sinh y * Real.sin s ≤ kernelN s y := by
  rw [kernelN]
  have he : 0 ≤ Real.cosh y - Real.cos s :=
    sub_nonneg.mpr ((Real.cos_le_one s).trans (Real.one_le_cosh _))
  apply le_of_sq_le_sq _ he
  rw [mul_pow,Real.sin_sq,Real.sinh_sq]
  linarith only [sq_nonneg (Real.cosh y*Real.cos s-1)]

theorem flux_mul (hn : 0 < kernelN s y)
    (hy : 0 ≤ y) (ha : s ≤ a * Real.sin s) (hp : 0 ≤ a) :
    s * kernelU s y ≤ s + a := by
  rw [kernelU,mul_add,mul_one,← mul_div_assoc]
  refine add_le_add le_rfl ((div_le_iff₀ hn).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (sinh_sin s y) hp,
    mul_le_mul_of_nonneg_right ha (Real.sinh_nonneg_iff.mpr hy)]

theorem flux_near (hs : s ∈ Ioc 0 (1/100)) (hn : 0 < kernelN s y) (hy : 0 ≤ y) :
    s * kernelU s y ≤ 11/10 := by
  have he : s ≤ 101/100*Real.sin s := by
    linarith only [sin_cubic_lower hs.1.le,hs.1,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs.1.le hs.2 2) hs.1.le]
  exact (flux_mul hn hy he (by norm_num)).trans (by linarith [hs.2])

theorem flux_far (hs : s ∈ Ioc 0 Real.pi) (hn : 0 < kernelN s y)
    (hy : 0 ≤ y) (hb : 3/10*s ≤ 2/(m:ℝ)*y) :
    s * weight m y * kernelU s y ≤ 10/3 := by
  have hx := weight_le m hy
  have hw : 0 < weight m y := Real.exp_pos _
  rcases le_total s (Real.pi/2) with hl|hl
  · have ha : s ≤ Real.pi/2*Real.sin s := by
      have he := Real.mul_le_sin hs.1.le hl
      rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at he
      linarith only [he]
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (flux_mul hn hy ha (by positivity)) hw.le).trans ?_
    have hp := hs.1
    exact (mul_le_of_le_one_right (by positivity) hx).trans (by linarith [Real.pi_lt_d2])
  have hc : Real.cos s ≤ 0 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hs.2 hl
    rwa [Real.cos_pi_div_two] at h
  have hu : kernelU s y ≤ 2 := by
    rw [kernelU]
    have hh : Real.sinh y ≤ kernelN s y := by
      rw [kernelN,Real.sinh_eq,Real.cosh_eq]
      linarith only [hc,Real.exp_pos (-y)]
    linarith only [(div_le_one hn).mpr hh]
  have he : s*weight m y ≤ 5/3 := by
    rw [weight,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2/(m:ℝ)*y),hb,hs.2,Real.pi_lt_d2]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hs.1.le hw.le)).trans (by linarith only [he])

end
end VortexM2.Axis
