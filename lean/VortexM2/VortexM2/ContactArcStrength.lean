import VortexM2.ContactArcCrest

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem curved (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY)
    (hz : z ∈ Ioc 0 y) :
    (4*y^2-z^2)*curvature (cutHeight G y) y ≤
      3*y^2*curvature (cutHeight G y) z := by
  let r := cutHeight G y
  have hr : r ∈ Icc 0 Real.pi := (layer_cut m hg.2 0 y).1
  have hp := hy.1
  have he : y ≤ 37/5000 := hy.2
  have hu : r ≤ 34/25*y := (cut_range hg hy).2
  have hN : kernelN r z ≤ 3/2*y^2 := by
    unfold kernelN
    linarith only [Tip.cosh_small (z := z) ⟨hz.1.le,by linarith [hz.2]⟩,
      one_sub_cos_le_quad r,pow_le_pow_left₀ hr.1 hu 2,pow_le_pow_left₀ hz.1.le hz.2 2,sq_nonneg y]
  have hf : (y^2-z^2)/2 ≤ kernelN r y - kernelN r z := by
    have h := add_cosh hz.1 (sub_nonneg.mpr hz.2)
    rw [add_sub_cancel] at h
    unfold kernelN
    linarith only [h]
  have h1 : (4*y^2-z^2)*kernelN r z ≤ 3*y^2*kernelN r y := by
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg y),mul_le_mul_of_nonneg_left hN
      (sub_nonneg.mpr (pow_le_pow_left₀ hz.1.le hz.2 2))]
  change _ * curvature r y ≤ _ * curvature r z
  rw [curvature,curvature,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (kernelN_angle_pos hp.ne' _) (kernelN_angle_pos hz.1.ne' _)]
  linarith only [mul_le_mul_of_nonneg_right h1 (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)]

theorem strong_debit (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) (ht : 0 < t)
    (hh : t < y) :
    (3*y^2*t^2+y*t^3/2)*curvature (cutHeight G y) y ≤ 3*y^2*loss (cutHeight G y) t y := by
  let r := cutHeight G y
  have hr : r ∈ Icc 0 Real.pi := (layer_cut m hg.2 0 y).1
  let f (x : ℝ) := ((4*y^2-(y-t)^2)*x^2-4/3*(y-t)*x^3-x^4/2)*curvature r y
  have he := growth (f := f) (g := fun x => 3*y^2*debit r (y-t) x) ht.le (by
    intro x hx
    refine ⟨2*x*(4*y^2-(y-t+x)^2)*curvature r y,_,?_,
      (debit_deriv hr (sub_pos.mpr hh) hx.1).const_mul _,?_⟩
    · convert (((((hasDerivAt_pow 2 x).const_mul (4*y^2-(y-t)^2)).sub
        ((hasDerivAt_pow 3 x).const_mul (4/3*(y-t)))).sub
        ((hasDerivAt_pow 4 x).div_const 2)).mul_const (curvature r y)) using 1
      norm_num
      left
      ring
    have hc := curved hg hy (z := y-t+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    linarith only [mul_le_mul_of_nonneg_left hc hx.1])
  rw [debit_eq hh]
  unfold f at he
  linarith only [he,mul_nonneg (mul_nonneg (sub_nonneg.mpr hh.le) (pow_nonneg ht.le 3))
    (kn hr hy.1)]

end
end VortexM2.ContactArc
