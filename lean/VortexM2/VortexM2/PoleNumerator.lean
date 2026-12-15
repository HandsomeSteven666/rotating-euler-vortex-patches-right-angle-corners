import VortexM2.PoleRatio

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem log_ratio (hu : u ∈ Icc (6/10) 1) :
    1386/1000-(1-u)-32/100*(1-u)^2 ≤ 2*Real.log (1+u) := by
  have h := Edge.growth (f := fun t => Real.log (1+t))
    (g := fun t => (t-1)/2-16/100*(1-t)^2) hu.2 (by
      intro t ht
      have hp : 0 < 1+t := by linarith [hu.1,ht.1]
      refine ⟨_,_,((hasDerivAt_id' t).const_add 1).log hp.ne',
        (((hasDerivAt_id' t).sub_const 1).div_const 2).sub
          ((((hasDerivAt_id' t).const_sub 1).pow 2).const_mul (16/100)),?_⟩
      norm_num
      rw [← one_div,div_le_iff₀ hp]
      nlinarith [hu.1,ht.1,ht.2])
  norm_num at h
  linarith only [h,Real.log_two_gt_d9]

theorem ratio_log (hx : x ∈ Icc 0 1) :
    num x ≤ 2*Real.log (1+ratio x^2) := by
  apply (log_poly hx).trans
  apply log_ratio
  have h : ratio x ≤ 1 := by
    unfold ratio
    linarith only [pow_le_pow_left₀ hx.1 hx.2 2,pow_le_pow_left₀ hx.1 hx.2 4,
      pow_le_pow_left₀ hx.1 hx.2 6]
  have hl : 788/1000 ≤ ratio x := by
    unfold ratio
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (by positivity)) (by positivity)) (by positivity)
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ ratio x) h 2]

theorem half_id (y : ℝ) : Real.cosh y - 1 = 2*Real.sinh (y/2)^2 := by
  have h := Real.cosh_two_mul (y/2)
  rw [show 2*(y/2)=y by ring] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (y/2)]

theorem num_le (hs : s ∈ Ioc 0 Real.pi) :
    num (coord s) ≤ 2*Real.log (kernelN s (center s)) - 2*Real.log (kernelN s 0) := by
  have hp := rate_den hs 0
  have h0 : 0 < kernelN s (center s) := rate_den hs _
  have h : 1+ratio (coord s)^2 ≤ kernelN s (center s) / kernelN s 0 := by
    rw [le_div_iff₀ hp,kernelN,Real.cosh_zero,show 1-Real.cos s=2*Real.sin (s/2)^2 from gap_eq s,
      kernelN]
    have he := pow_le_pow_left₀ (show 0 ≤ ratio (coord s)*Real.sin (s/2) from
      mul_nonneg (by unfold ratio; positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
        (half_pos hs.1).le (by linarith [hs.1,hs.2]))) (ray hs) 2
    have hv : 1-Real.cos s=2*Real.sin (s/2)^2 := gap_eq s
    linarith only [he,hv,half_id (center s)]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_div h0.ne' hp.ne'] at hl
  linarith only [hl,ratio_log (limits ⟨hs.1.le,hs.2⟩)]

end
end VortexM2.Pole
