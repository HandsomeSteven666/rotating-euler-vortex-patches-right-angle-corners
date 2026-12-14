import VortexM2.EdgeVariation

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem shape (hy : 0 < y) (hz : z ∈ Icc 0 y)
    (hl : 79/100*y ≤ r) (hu : r ≤ 34/25*y) :
    (14/5*y^2-29/25*z^2)*(r^2+z^2) ≤ 39/10*r*y^3 := by
  let R := 34/25*y
  let A := 14/5*y^2-29/25*z^2
  have hz' := pow_le_pow_left₀ hz.1 hz.2 2
  have hn : 0 ≤ A := by unfold A; linarith only [hz',sq_nonneg y]
  have h : R*(r^2+z^2) ≤ r*(R^2+z^2) := by
    have hh : z^2 ≤ r*R := by
      unfold R
      linarith only [hz',mul_le_mul_of_nonneg_right hl hy.le,sq_nonneg y]
    linarith only [mul_nonneg (sub_nonneg.mpr (show r ≤ R from hu)) (sub_nonneg.mpr hh)]
  have he : A*(R^2+z^2) ≤ 39/10*R*y^3 := by
    unfold A R
    linarith only [sq_nonneg (z^2-29/100*y^2),sq_nonneg (y*z),sq_nonneg (y^2)]
  have hr : 0 ≤ r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < R from mul_pos (by norm_num) hy)
  change R*(A*(r^2+z^2)) ≤ _
  calc
    _ = A*(R*(r^2+z^2)) := by ring
    _ ≤ A*(r*(R^2+z^2)) := mul_le_mul_of_nonneg_left h hn
    _ = r*(A*(R^2+z^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hr).trans_eq (by ring)

theorem mass_rate (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) (hz : z ∈ Ioc 0 y) :
    (14/5*y^2-29/25*z^2)/y^3 ≤ 2*curvature (cutHeight G y) z := by
  let r := cutHeight G y
  obtain ⟨hl,hu⟩ := cut_range hg hy
  have he : y ≤ 37/5000 := hy.2
  have hp := hy.1
  have h0 : 0 ≤ r := by unfold r; linarith
  have hs := sin_short (z := r) ⟨h0,by unfold r; linarith⟩
  have hN : kernelN r z ≤ 501/1000*(r^2+z^2) := by
    unfold kernelN
    linarith only [Tip.cosh_small (z := z) ⟨hz.1.le,by linarith [hz.2]⟩,
      one_sub_cos_le_quad r,sq_nonneg r]
  have hn : 0 ≤ 14/5*y^2-29/25*z^2 := by
    linarith only [pow_le_pow_left₀ hz.1.le hz.2 2,sq_nonneg y]
  change _ ≤ 2*curvature r z
  rw [curvature,← mul_div_assoc,div_le_div_iff₀ (by positivity) (kernelN_angle_pos hz.1.ne' _)]
  linarith only [mul_le_mul_of_nonneg_left hN hn,shape hp ⟨hz.1.le,hz.2⟩ hl hu,
    mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 3),mul_nonneg h0 (pow_nonneg hp.le 3)]

theorem mass_min (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    237/100 ≤ weight m y*J (cutHeight G y) 0 y := by
  let f (x : ℝ) := (14/5*y^2*x-29/75*x^3)/y^3
  have hr := (layer_cut m hg.2 0 y).1
  have hp := hy.1
  have he : f y - f (y/1000) ≤ J (cutHeight G y) 0 y - J (cutHeight G y) 0 (y/1000) := by
    apply growth (f := f) (g := J _ _) (by linarith)
    intro z hz
    have hz' : z ∈ Ioc 0 y := ⟨by linarith [hz.1],hz.2⟩
    refine ⟨_,_,?_,dmass hr hz'.1,mass_rate hg hy hz'⟩
    convert ((((hasDerivAt_id' z).const_mul (14/5*y^2)).sub
      ((hasDerivAt_pow 3 z).const_mul (29/75))).div_const (y^3)) using 1
    norm_num
    ring
  have hf : 12/5 ≤ f y - f (y/1000) := by
    unfold f
    rw [← sub_div,le_div_iff₀ (by positivity)]
    linarith only [pow_nonneg hp.le 3]
  have hh : 12/5 ≤ J (cutHeight G y) 0 y := by
    linarith only [he,hf,(jbound hr 0 (show 0 < y/1000 by positivity)).1]
  exact le_trans (by norm_num : (237:ℝ)/100 ≤ 997/1000*(12/5))
    (mul_le_mul (dense hm hy) hh (by norm_num) (wpos m y).le)

end
end VortexM2.Edge
