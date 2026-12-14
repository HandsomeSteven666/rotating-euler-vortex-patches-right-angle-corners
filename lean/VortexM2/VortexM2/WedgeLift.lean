import VortexM2.WedgeGain

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

theorem far_lower (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (hdr : d ≤ r) (hv : 0 < v) :
    curvature r v*d^2/128 ≤ gainA r v d := by
  have hh : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hd.1).le,by linarith [hd.1,hd.2]⟩
  have he : gainA r v (d/2) ≤ gainA r v d :=
    gain_mono hr hv hh ⟨hd.1.le,hd.2⟩ (by linarith [hd.1])
  let f (x : ℝ) := curvature r v/32*x^2
  have h : f (d/2) - f 0 ≤ gainA r v (d/2) - gainA r v 0 := by
    apply low_gain r hv hh.1
    intro x hx
    have hn := angular (show |r| ≤ Real.pi by rw [abs_of_nonneg hr.1]; exact hr.2) v
    have h0 : 0 ≤ kernelN r v := (kernelN_angle_pos hv.ne' _).le
    have ha : (r+x)^2 ≤ (3*r/2)^2 := pow_le_pow_left₀ (add_nonneg hr.1 hx.1)
      (by linarith [hx.2]) 2
    have hb : kernelN (r+x) v ≤ 16*kernelN r v := by
      unfold kernelN at *
      linarith only [one_sub_cos_le_quad (r+x),Real.cos_le_one r,hn,h0,ha]
    refine ⟨curvature r v/32*(2*x),?_,?_⟩
    · apply le_trans _ (sandwich _ _ hv).1
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
      have hs' := sin_low (show x ∈ Icc 0 (Real.pi/2) from
        ⟨hx.1,by linarith [hx.2,hd.2]⟩)
      have hh' := mul_le_mul (mul_le_mul_of_nonneg_left hs' hs)
        (show kernelN (r+x) v ≤ 16*kernelN r v from hb)
        (kernelN_angle_pos hv.ne' _).le
        (mul_nonneg hs (by linarith [hx.1]))
      unfold curvature
      have hN := kernelN_angle_pos hv.ne' r
      have hN' := kernelN_angle_pos hv.ne' (r+x)
      rw [div_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hN']
      linarith only [hh']
    convert (hasDerivAt_pow 2 x).const_mul (curvature r v/32) using 1
    norm_num
  rw [zero_gain] at h
  unfold f at h
  linarith only [h,he]

theorem near_jump (hr : r ∈ Icc 0 (Real.pi/2)) (hx : x ∈ Ioc 0 (Real.pi/2))
    (hv : v ∈ Ioc 0 1) (hvx : v ≤ x) (hy : 0 ≤ y) (hk : 1 ≤ k)
    (hy' : y ≤ k*r) (hsq : y*r ≤ x^2) :
    y/(12*k)/x ≤ jump r v x := by
  have hp := hx.1
  have hkp : 0 < k := by linarith
  have hq := sin_low hr
  have hu := sin_low (Ioc_subset_Icc_self hx)
  have ht := mul_le_mul hq hu (by positivity) (by linarith [hr.1])
  have hb : kernelN (r+x) v ≤ r^2+4*x^2 := by
    linarith only [near_upper (r+x) (Ioc_subset_Icc_self hv),
      pow_le_pow_left₀ hv.1.le hvx 2,sq_nonneg (r-x)]
  have hc : y*kernelN (r+x) v ≤ 5*k*r*x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hb hy,
      mul_le_mul_of_nonneg_right hsq hr.1,mul_le_mul_of_nonneg_right hy' (sq_nonneg x),
      mul_le_mul_of_nonneg_right hk (mul_nonneg hr.1 (sq_nonneg x))]
  apply le_trans _ (sandwich _ _ hv.1).1
  have hn := kernelN_angle_pos hv.1.ne' (r+x)
  rw [div_div,div_le_div_iff₀ (by positivity) hn]
  linarith only [hc,mul_le_mul_of_nonneg_right ht (mul_pos hkp hp).le,
    mul_nonneg (mul_nonneg hkp.le hr.1) (sq_nonneg x)]
#print axioms near_jump

end
end VortexM2.Wedge
