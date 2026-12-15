import VortexM2.PoleProfile
import VortexM2.LongArcQuartic

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem cos6 (hx : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ Real.cos x := by
  have h := Edge.growth (f := fun t => 1-t^2/2+t^4/24-t^6/720) (g := Real.cos) hx (by
    intro t ht
    refine ⟨_,_,((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720),
      Real.hasDerivAt_cos _,?_⟩
    norm_num
    linarith only [Corner.sine_upper ht.1])
  norm_num at h
  linarith only [h]

theorem sin7 (hx : 0 ≤ x) :
    x*(1-x^2/6+x^4/120-x^6/5040) ≤ Real.sin x := by
  have h := Edge.growth (f := fun t => t-t^3/6+t^5/120-t^7/5040) (g := Real.sin) hx (by
    intro t ht
    refine ⟨_,_,((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)),
      Real.hasDerivAt_sin _,?_⟩
    norm_num
    linarith only [cos6 ht.1])
  norm_num at h
  linarith only [h]

theorem sinh3 (hx : 0 ≤ x) : x + x^3/6 ≤ Real.sinh x := by
  have h := Edge.growth (f := fun t => t+t^3/6) (g := Real.sinh) hx (by
    intro t _
    refine ⟨_,_,(hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 6),
      Real.hasDerivAt_sinh _,?_⟩
    have he := Wedge.radial 0 t
    norm_num [kernelN] at he ⊢
    linarith only [he])
  simpa using h

theorem sinh5 (hx : 0 ≤ x) :
    x*(1+x^2/6+x^4/120) ≤ Real.sinh x := by
  have hc (u : ℝ) (hu : 0 ≤ u) : 1+u^2/2+u^4/24 ≤ Real.cosh u := by
    have h := Edge.growth (f := fun t => 1+t^2/2+t^4/24) (g := Real.cosh) hu (by
      intro t ht
      refine ⟨_,_,(((hasDerivAt_pow 2 t).div_const 2).const_add 1).add
        ((hasDerivAt_pow 4 t).div_const 24),Real.hasDerivAt_cosh _,?_⟩
      norm_num
      linarith only [sinh3 ht.1])
    norm_num at h
    linarith only [h]
  have h := Edge.growth (f := fun t => t+t^3/6+t^5/120) (g := Real.sinh) hx (by
    intro t ht
    refine ⟨_,_,((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120),Real.hasDerivAt_sinh _,?_⟩
    norm_num
    linarith only [hc t ht.1])
  norm_num at h
  linarith only [h]

theorem cosh_tight (hx : x ∈ Icc 0 (9/5)) :
    Real.cosh x - 1 ≤ x^2/2+x^4/20 := by
  have hs (u : ℝ) (hu : u ∈ Icc 0 (9/5)) : Real.sinh u ≤ u+u^3/6+7/500*u^5 := by
    have h := Edge.growth (f := Real.sinh) (g := fun t => t+t^3/6+7/500*t^5) hu.1 (by
      intro t ht
      refine ⟨_,_,Real.hasDerivAt_sinh _,((hasDerivAt_id' t).add
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).const_mul (7/500)),?_⟩
      norm_num
      linarith only [LongArc.cosh_upper (y := t) ⟨ht.1,ht.2.trans hu.2⟩])
    simpa using h
  have h := Edge.growth (f := Real.cosh) (g := fun t => t^2/2+t^4/24+7/3000*t^6) hx.1 (by
    intro t ht
    refine ⟨_,_,Real.hasDerivAt_cosh _,(((hasDerivAt_pow 2 t).div_const 2).add
      ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 6 t).const_mul (7/3000)),?_⟩
    norm_num
    linarith only [hs t ⟨ht.1,ht.2.trans hx.2⟩])
  norm_num at h
  linarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2)
    (pow_nonneg hx.1 4),pow_nonneg hx.1 4]

end
end VortexM2.Pole
