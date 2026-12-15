import VortexM2.AnglePrimitive
import VortexM2.ContactArcComplete

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem trig (hx : x ∈ Icc 0 (2*Real.pi)) :
    x*Real.sin x ≤ 2*(1-Real.cos x) := by
  rcases le_or_gt x Real.pi with h|h
  · have hh := growth (f := fun z => z*Real.sin z) (g := fun z => 2*(1-Real.cos z)) hx.1 (by
      intro z hz
      have hs := growth (f := fun t => t*Real.cos t) (g := Real.sin) hz.1 (by
        intro t ht
        refine ⟨_,_,(hasDerivAt_id' t).mul (Real.hasDerivAt_cos t),Real.hasDerivAt_sin t,?_⟩
        linarith only [mul_nonneg ht.1
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (hz.2.trans h)))])
      refine ⟨_,_,(hasDerivAt_id' z).mul (Real.hasDerivAt_sin z),
        ((Real.hasDerivAt_cos z).const_sub 1).const_mul 2,?_⟩
      simp only [zero_mul,sub_zero,Real.sin_zero] at hs
      linarith)
    simpa using hh
  have ha := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.2)
    (by linarith : 2*Real.pi-x ≤ Real.pi)
  rw [Real.sin_two_pi_sub] at ha
  exact (mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith)).trans
    (mul_nonneg two_pos.le (sub_nonneg.mpr (Real.cos_le_one _)))

theorem ratio_anti (hv : 0 < v) (ha : 0 ≤ a) (hb : b ≤ 2*Real.pi) (h : a ≤ b) :
    kernelN b v/(b^2+v^2) ≤ kernelN a v/(a^2+v^2) := by
  let f (x : ℝ) := kernelN x v/(x^2+v^2)
  have hh := growth (f := f) (g := fun _ => 0) h (by
    intro x hx
    have hp := ha.trans hx.1
    have hz : 0 < x^2+v^2 := by positivity
    refine ⟨_,_,((Real.hasDerivAt_cos x).const_sub (Real.cosh v)).div
      ((hasDerivAt_pow 2 x).add_const (v^2)) hz.ne',hasDerivAt_const _ _,?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hr : v^2 ≤ 2*(Real.cosh v-1) := by simpa [kernelN] using (radial 0 v)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (trig ⟨hp,hx.2.trans hb⟩) hp,
      mul_le_mul_of_nonneg_right (sin_up hp) (sq_nonneg v),
      mul_le_mul_of_nonneg_left hr hp])
  simpa [f] using hh

end
end VortexM2.Sharp
