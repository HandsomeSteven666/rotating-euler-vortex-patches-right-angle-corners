import VortexM2.ContactArcParabola

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem rate_by_shape (hab : b ≤ a) (hb : 0 ≤ b) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) (hz : z ∈ Ioc 0 y)
    (h : (a*y^2-b*z^2)*((cutHeight G y)^2+z^2) ≤ 3987/1000*cutHeight G y*y^3) :
    (a*y^2-b*z^2)/y^3 ≤ 2*curvature (cutHeight G y) z := by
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
  have hn : 0 ≤ a*y^2-b*z^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2 2) hb,
      mul_le_mul_of_nonneg_right hab (sq_nonneg y)]
  change _ ≤ 2*curvature r z
  rw [curvature,← mul_div_assoc,div_le_div_iff₀ (by positivity) (kernelN_angle_pos hz.1.ne' _)]
  linarith only [mul_le_mul_of_nonneg_left hN hn,h,
    mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 3),mul_nonneg h0 (pow_nonneg hp.le 3)]

theorem mass_by_shape {c : ℝ} (hab : b ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hca : c ≤ a-b/3-a/10000)
    (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY)
    (h : ∀ z ∈ Ioc 0 y, (a*y^2-b*z^2)*((cutHeight G y)^2+z^2) ≤
      3987/1000*cutHeight G y*y^3) :
    997/1000*c ≤ weight m y*J (cutHeight G y) 0 y := by
  let f (x : ℝ) := (a*y^2*x-b/3*x^3)/y^3
  have hr := (layer_cut m hg.2 0 y).1
  have hp := hy.1
  have he : f y - f (y/10000) ≤ J (cutHeight G y) 0 y - J (cutHeight G y) 0 (y/10000) := by
    apply growth (f := f) (g := J _ _) (by linarith)
    intro z hz
    have hz' : z ∈ Ioc 0 y := ⟨by linarith [hz.1],hz.2⟩
    refine ⟨_,_,?_,dmass hr hz'.1,rate_by_shape hab hb hg hy hz' (h z hz')⟩
    convert ((((hasDerivAt_id' z).const_mul (a*y^2)).sub
      ((hasDerivAt_pow 3 z).const_mul (b/3))).div_const (y^3)) using 1
    norm_num
    ring
  have hf : c ≤ f y - f (y/10000) := by
    unfold f
    rw [← sub_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hca (pow_nonneg hp.le 3),
      mul_nonneg hb (pow_nonneg hp.le 3)]
  have hh : c ≤ J (cutHeight G y) 0 y := by
    linarith only [he,hf,(jbound hr 0 (show 0 < y/10000 by positivity)).1]
  exact mul_le_mul (dense hm hy) hh hc (wpos m y).le

def minMass (m : ℕ) : ℝ := if m = 5 then 255/100 else 247/100

theorem mass_floor (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    minMass m ≤ weight m y*J (cutHeight G y) 0 y := by
  have hl := start_cut hg hy
  by_cases h : m = 5
  · subst m
    refine le_trans ?_ (mass_by_shape (a := 29835/10000) (b := 1266/1000) (c := 256/100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hg hy
      (fun _ hz => narrow_shape hy.1 ⟨hz.1.le,hz.2⟩ hl (fifth_cut hg hy)))
    norm_num [minMass]
  refine le_trans ?_ (mass_by_shape (a := 28632/10000) (b := 11379/10000) (c := 248/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hg hy
    (fun _ hz => wide_shape hy.1 ⟨hz.1.le,hz.2⟩ hl (cut_range hg hy).2))
  norm_num [minMass,h]

end
end VortexM2.ContactArc
