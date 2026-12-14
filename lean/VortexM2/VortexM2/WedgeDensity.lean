import VortexM2.WedgeLoss

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

theorem heavy (hm : 9 ≤ m) (hy : y ≤ capFor m) : 1/4 ≤ weight m y := by
  have h : 2/(m:ℝ)*y ≤ 6/5 := (mul_le_mul_of_nonneg_left hy
    (Vertical.rate_pos (by omega : 1 ≤ m)).le).trans (Barrier.small_b hm)
  have hh : Real.exp (2/(m:ℝ)*y) ≤ 4 := by
    refine (Real.exp_le_exp.mpr (show 2/(m:ℝ)*y ≤ Real.log 2+Real.log 2 by
      linarith only [h,two_thirds_lt_log_two])).trans ?_
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [weight,neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hh

open Reflected in
theorem mass0 (hy : 0 < y) : mass y 0 ≤ 1+2/y := by
  have h := kernelN_angle_pos hy.ne' 0
  have hu := Real.add_one_le_exp y
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hf : mass y 0 = 1+2/(Real.exp y-1) := by
    rw [mass,Panels.Nz,Real.sinh_eq,Real.exp_neg]
    field_simp
    ring
  rw [hf]
  exact add_le_add_left (div_le_div_of_nonneg_left two_pos.le hy (by linarith)) _

open Reflected in
theorem enough (hr : r ∈ Icc 0 Real.pi) (hy : y ∈ Ioc 0 6) (ht : t ≤ 100*y)
    (hd : 1000000*d ≤ t) (hrd : r ≤ d) :
    2*Real.pi-1/100 ≤ J r 0 y := by
  have h0 := hy.1
  have hi := mass_cont hy.1
  have hh : (∫ s in (0:ℝ)..r, mass y s) ≤ (∫ _ in (0:ℝ)..r, 1+2/y) := by
    apply intervalIntegral.integral_mono_on hr.1 (hi.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    exact fun _ hs => (mass_anti hy.1 (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hs.1,hs.2.trans hr.2⟩ hs.1).trans (mass0 hy.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
  have hx : r*(1+2/y) ≤ 1/200 := by
    rw [show r*(1+2/y)=r+r*2/y by ring,← le_sub_iff_add_le',div_le_iff₀ h0]
    linarith only [ht,hd,hrd,mul_le_mul_of_nonneg_left hy.2 hr.1,hr.1,h0]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 r) (hi.intervalIntegrable _ Real.pi)
  have hf : (∫ s in (0:ℝ)..Real.pi, mass y s) = Real.pi := poisson_half_mean hy.1
  rw [zeroJ r hy.1]
  linarith only [he,hf,hh,hx]

theorem deep_right (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (ht : 0 < t) (hd' : 1000000*d ≤ t) (hy : y ∈ Ioc 0 12) (he : 2*t ≤ y) :
    net r d t y ≤ 0 := by
  have hh : t < y := by linarith
  have hi := far_upper hr hd (by linarith [hd.1] : d ≤ y-t) hy (by linarith)
  have hx : 18000000*d^2 ≤ t^2/2 := by
    linarith only [pow_le_pow_left₀ (by linarith [hd.1]) hd' 2,sq_nonneg d]
  rw [net,abs_of_neg (sub_neg.mpr hh),neg_sub]
  linarith only [hi,(back hr ht hh).1,mul_le_mul_of_nonneg_right hx (kn hr hy.1)]

theorem deep_left (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (ht : 0 < t) (hd' : t*R0^2 ≤ d) (hh : t < y) (hdr : d ≤ r) :
    0 ≤ net r d t y := by
  have hi := far_lower hr hd hdr (sub_pos.mpr hh)
  have hR : 16 ≤ R0^2 := by
    have h := Real.add_one_le_exp (12000*K)
    have h' : 4 ≤ R0 := by unfold R0; linarith [K1]
    nlinarith
  have hx : 2*t^2 ≤ d^2/128 := by
    have hx' : 16*t ≤ d := by linarith [mul_le_mul_of_nonneg_left hR ht.le]
    linarith only [pow_le_pow_left₀ (by positivity) hx' 2]
  rw [net,abs_of_neg (sub_neg.mpr hh),neg_sub]
  linarith only [hi,(back hr ht hh).2,mul_le_mul_of_nonneg_right hx (kn hr (sub_pos.mpr hh))]
#print axioms deep_left

end
end VortexM2.Wedge
