import VortexM2.ContactArcMassFloor

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem scaled_price (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY)
    (hz : z ∈ Icc y endY) :
    94/100*y/z^2 ≤ weight m y*curvature (cutHeight G y) z := by
  let r := cutHeight G y
  have hl : 79/100*y ≤ r := (cut_range hg hy).1
  have hu : r ≤ 34/25*y := (cut_range hg hy).2
  have hp := hy.1
  have he : y ≤ 37/5000 := hy.2
  have hs := sin_short (z := r) ⟨by linarith,by linarith⟩
  have hz' := hp.trans_le hz.1
  have hN : kernelN r z ≤ 501/1000*(r^2+z^2) := by
    unfold kernelN
    linarith only [Tip.cosh_small (z := z) ⟨hz'.le,by have h : z ≤ 37/5000 := hz.2; linarith⟩,
      one_sub_cos_le_quad r,sq_nonneg r]
  have hh : 947/1000*(501/1000*(r^2+y^2)) ≤ y*Real.sin r := by
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_nonneg (sub_nonneg.mpr hl)
      (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hu hp.le,sq_nonneg y]
  have hc : 947/1000*y/z^2 ≤ curvature r z := by
    rw [curvature,div_le_div_iff₀ (by positivity) (kernelN_angle_pos hz'.ne' _)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z),
      mul_le_mul_of_nonneg_right hN (sq_nonneg y),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hz.1 2) (sq_nonneg r)]
  refine le_trans ?_ (mul_le_mul (dense hm hy) hc (by positivity) (wpos m y).le)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem slope (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY)
    (hz : z ∈ Icc y endY) :
    2*(94/100)*(z-y)/z ≤ weight m y*(J (cutHeight G y) 0 z-J (cutHeight G y) 0 y) := by
  have hp := hy.1
  have hr := (layer_cut m hg.2 0 y).1
  have hh := growth (f := fun x => -(2*(94/100)*y)/x)
    (g := fun x => weight m y*J (cutHeight G y) 0 x) hz.1 (by
    intro x hx
    have hx' := hp.trans_le hx.1
    refine ⟨2*(94/100)*y/x^2,_,?_,(dmass hr hx').const_mul _,?_⟩
    · convert (hasDerivAt_const x (-(2*(94/100)*y))).div (hasDerivAt_id' x) hx'.ne' using 1
      ring
    rw [show 2*(94/100)*y/x^2 = 2*(94/100*y/x^2) by ring]
    linarith only [scaled_price hm hg hy (z := x) ⟨hx.1,hx.2.trans hz.2⟩])
  have hz' := hp.trans_le hz.1
  rw [mul_sub (weight m y)]
  exact le_trans (le_of_eq (by field_simp; ring)) hh

end
end VortexM2.ContactArc
