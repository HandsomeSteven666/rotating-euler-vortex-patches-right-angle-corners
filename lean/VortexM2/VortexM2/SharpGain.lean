import VortexM2.SharpDeep

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem jump_minor (hr : r ∈ Icc 0 (1/50)) (hv : v ∈ Ioc 0 (1/50))
    (hd : d ∈ Ioc 0 (1/50)) (hx : x ∈ Icc 0 d) :
    398/100*r*x*(r^2+v^2+d^2-x^2) ≤ (denom r v d)^2*jump r v x := by
  have hr' : r ∈ Icc 0 Real.pi := ⟨hr.1,by linarith [hr.2,Real.pi_gt_three]⟩
  have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1,hx.2.trans (show d ≤ Real.pi by linarith [hd.2,Real.pi_gt_three])⟩
  have hj : 0 ≤ jump r v x := sub_nonneg.mpr (Real.log_le_log
    (kernelN_angle_pos hv.1.ne' _) (by
      rw [← sub_nonneg,diff]
      exact mul_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr'.2))
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx'.2)))
  have hn : Real.cosh v-Real.cos r*Real.cos x ≤ 501/1000*(r^2+v^2+x^2) := by
    linarith only [Tip.cosh_small ⟨hv.1.le,hv.2⟩,one_sub_cos_le_quad x,one_sub_cos_le_quad r,
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) (sub_nonneg.mpr (Real.cos_le_one r)),
      sq_nonneg x,sq_nonneg r]
  have hh : 398/100*r*x ≤ (r^2+v^2+x^2)*jump r v x := by
    have h := sin_short (z := x) ⟨hx.1,by linarith [hd.2,hx.2]⟩
    linarith only [(Edge.pair hr' hx' hv.1).1,mul_le_mul (sin_short hr) h
      (mul_nonneg (by norm_num) hx.1) (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr'.2),
      mul_le_mul_of_nonneg_right hn hj,mul_nonneg hr.1 hx.1]
  have he : 0 ≤ r^2+v^2+d^2-x^2 := by
    linarith only [sq_nonneg r,sq_nonneg v,pow_le_pow_left₀ hx.1 hx.2 2]
  unfold denom
  linarith only [mul_le_mul_of_nonneg_right hh he,
    mul_nonneg (sq_nonneg (x^2-d^2/2)) hj]

theorem gain_min (hr : r ∈ Icc 0 (1/50)) (hv : v ∈ Ioc 0 (1/50)) (hd : d ∈ Ioc 0 (1/50)) :
    199/100*r*d^2 ≤ denom r v d*gainA r v d := by
  let f (x : ℝ) := 199/100*r*((r^2+v^2+d^2)*x^2-x^4/2)
  have h := growth (f := f) (g := fun x => (denom r v d)^2*gainA r v x) hd.1.le (by
    intro x hx
    refine ⟨_,_,?_,(dg r hv.1 x).const_mul _,jump_minor hr hv hd hx⟩
    convert ((((hasDerivAt_pow 2 x).const_mul (r^2+v^2+d^2)).sub
      ((hasDerivAt_pow 4 x).div_const 2)).const_mul (199/100*r)) using 1
    norm_num
    ring)
  simp only [f,zero_gain,zero_pow,Ne,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,zero_div,sub_zero] at h
  have hp : 0 < denom r v d := by unfold denom; have := hd.1; positivity
  apply le_of_mul_le_mul_left _ hp
  unfold denom at *
  linarith only [h]

end
end VortexM2.Sharp
