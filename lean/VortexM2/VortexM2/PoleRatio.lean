import VortexM2.PoleNumeratorPoly

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem sine_anti (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 2) : sine b ≤ sine a := by
  have hh := pow_le_pow_left₀ ha hb 2
  have hi : a^2+b^2 ≤ 8 := by
    linarith only [hh,pow_le_pow_left₀ (ha.trans hb) hc 2]
  unfold sine
  linarith only [hh,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hh)]

theorem ray (hs : s ∈ Ioc 0 Real.pi) :
    ratio (coord s) * Real.sin (s/2) ≤ Real.sinh (center s/2) := by
  have hx := limits ⟨hs.1.le,hs.2⟩
  have he : 0 ≤ 1-coord s := sub_nonneg.mpr hx.2
  have hr : 0 ≤ ratio (coord s) := by unfold ratio; positivity
  have hp := half_pos hs.1
  have h1 : Real.sin (s/2) ≤ s/2*sine (31415/20000*(1-coord s)) := by
    apply (show Real.sin (s/2) ≤ s/2*sine (s/2) by
      unfold sine
      linarith only [Corner.sine_upper hp.le]).trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply sine_anti (by positivity) _ (by linarith [hs.2,Real.pi_lt_d2])
    linarith only [recover s,mul_le_mul_of_nonneg_right Real.pi_gt_d4.le he]
  have ha : 0 ≤ left (coord s) := by
    have : 0 ≤ 1-coord s^2 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
    unfold left lo
    positivity
  have hb : left (coord s) ≤ center s/2 := by unfold left; linarith only [(profile hs).1]
  have hh : hyp (left (coord s)) ≤ hyp (center s/2) := by
    unfold hyp
    linarith only [pow_le_pow_left₀ ha hb 2,pow_le_pow_left₀ ha hb 4]
  have hu : s/2*((1+coord s)/2*lo (coord s)) ≤ center s/2 := by
    have h0 : centerA s = s*(1+coord s)/2 := by unfold centerA coord; ring
    rw [show s/2*((1+coord s)/2*lo (coord s))=centerA s*lo (coord s)/2 by rw [h0]; ring]
    exact div_le_div_of_nonneg_right (shape hs).1 (by norm_num)
  have h2 := mul_le_mul hu hh (by unfold hyp; positivity) (ha.trans hb)
  have h3 := sinh5 (ha.trans hb)
  unfold hyp at h2
  have h4 := mul_le_mul_of_nonneg_left (ratio_poly hx) hp.le
  unfold hyp at h4
  linarith only [mul_le_mul_of_nonneg_left h1 hr,h2,h3,h4]

end
end VortexM2.Pole
