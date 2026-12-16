import VortexM2.ExchangeKernel

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

theorem quadratic (x : ℝ) : x^2/2 ≤ Real.cosh x-1 := by
  have he := Real.cosh_two_mul (|x|/2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),Real.cosh_abs] at he
  have hh := pow_le_pow_left₀ (show 0 ≤ |x|/2 by positivity)
    (Real.self_le_sinh_iff.mpr (show 0 ≤ |x|/2 by positivity)) 2
  rw [div_pow,sq_abs] at hh
  linarith only [he,hh,Real.cosh_sq_sub_sinh_sq (|x|/2)]

theorem gap_height (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (ht : Regular s t)
    (hc : Clip.excess s r x t y ≠ 0) : |x-y| ≤ r := by
  have hm : kernelDminus s x t y < Clip.limit r := by
    by_contra! h
    have hu := h.trans (Clip.direct (Ioc_subset_Icc_self hs) ht x y).2
    exact hc (by rw [Clip.excess,Clip.drop_zero h,Clip.drop_zero hu,add_zero])
  have ha : 2/Real.pi^2 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [Real.pi_gt_three]
  have hh := hm.trans_le (mul_le_mul_of_nonneg_right ha (sq_nonneg r))
  rw [kernelDminus] at hh
  apply le_of_sq_le_sq _ hr.le
  rw [sq_abs]
  linarith only [quadratic (x-y),Real.cos_le_one (t-s),hh]

theorem weight_diff (hm : 2 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |weight m x-weight m y| ≤ |x-y| := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have he (u : ℝ) (_ : u ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (weight m) (weight m u * (-(2/(m:ℝ)))) (Ici 0) u :=
    ((hasDerivAt_id' u).const_mul (-(2/(m:ℝ)))).exp.hasDerivWithinAt.congr_deriv (by simp [weight])
  have hh (u : ℝ) (hu : u ∈ Ici (0:ℝ)) : ‖weight m u * (-(2/(m:ℝ)))‖ ≤ 1 := by
    have hv : 0 < weight m u := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/m),
      abs_of_pos hv]
    exact (mul_le_of_le_one_right hv.le ((div_le_one hp).mpr h2)).trans
      (weight_le m hu)
  have ht := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le he hh hy hx
  simpa only [Real.norm_eq_abs,one_mul] using ht

end
end VortexM2.Exchange
