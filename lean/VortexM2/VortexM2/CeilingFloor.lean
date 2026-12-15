import VortexM2.CeilingShift

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem strong_den (hs : s ∈ Ioc 0 Real.pi) (hl : s ≤ Real.pi/2) :
    5/6*s^2 ≤ kernelN s (old s) := by
  have hp := hs.1
  have hu : s ≤ old s := by simpa only [min_eq_left hl] using minimum hs
  have hx : s^2 ≤ 3 := by
    linarith only [pow_le_pow_left₀ hp.le
      (show s ≤ 8/5 by linarith [Real.pi_lt_d2,hl]) 2]
  have hh : 7/16*s ≤ Real.sin (s/2) := by
    linarith only [sin_cubic_lower (half_pos hp).le,mul_le_mul_of_nonneg_right hx hp.le]
  rw [radial,gap_eq]
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,Wedge.cosh_low (old s),
    pow_le_pow_left₀ hp.le hu 2,sq_nonneg s]

theorem cmp_avg (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi) :
    avg d (old d) s (old s) ≤ kernelN s (old s)*(1+3*(min d 1/s)^2) := by
  have hp := hs.1
  have hn := rate_den hs (old s)
  obtain ⟨ha,hb⟩ := shift_bound (old_bounds hd).1 (Corner.size hs).1 s
  rw [shift_eq,mul_add,mul_one]
  apply (add_le_add_iff_left _).mpr
  rcases le_or_gt s (Real.pi/2) with hl|hl
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos hp 2).ne']
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg s),mul_le_mul_of_nonneg_right
      (strong_den hs hl) (sq_nonneg (min d 1))]
  exact (hb hl.le hs.2).trans (by positivity)

theorem lower_log (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s)
    (ht : ℝ) (hy : ℝ) (hr : 0 < r) (ha : avg d ht s hy ≤ kernelN s hy*r) :
    -2*Real.log r ≤ kernelW d ht s hy := by
  obtain ⟨_,hm,hp⟩ := regular_cos_angles ⟨hd.1.le,hd.2⟩ hs.1 hs.2.1 hs.2.2
  have h1 : 0 < kernelDminus d ht s hy := sub_pos.mpr (hm.trans_le (Real.one_le_cosh _))
  have h2 : 0 < kernelDplus d ht s hy := sub_pos.mpr (hp.trans_le (Real.one_le_cosh _))
  have hn := rate_den hs.1 hy
  let A := Real.exp ht * (kernelN s hy*r)
  have hA : 0 < A := by unfold A; positivity
  have hh : kernelDminus d ht s hy+kernelDplus d ht s hy ≤ 2*A := by
    rw [avg,Real.exp_neg,mul_div_assoc,inv_mul_le_iff₀ (Real.exp_pos _)] at ha
    unfold A
    linarith only [ha]
  have he : Real.log A = ht+Real.log (kernelN s hy)+Real.log r := by
    rw [show A = Real.exp ht * (kernelN s hy*r) from rfl,Real.log_mul (Real.exp_pos _).ne'
      (mul_pos hn hr).ne',Real.log_exp,Real.log_mul hn.ne' hr.ne']
    ring
  unfold kernelW
  apply le_of_mul_le_mul_left _ hA
  linarith only [Tip.tangent h1 hA,Tip.tangent h2 hA,hh,congrArg (A * ·) he]

end
end VortexM2.Ceiling
