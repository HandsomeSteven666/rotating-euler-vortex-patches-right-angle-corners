import VortexM2.LongArcFour

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem cos_upper (hs : s ∈ Ioc 0 Real.pi) :
    1-Real.cos s ≤ s^2/2-27/1000*s^4 := by
  have hp := hs.1
  have he := Edge.growth (f := fun x => -Real.cos x)
    (g := fun x => x^2/2-x^4/24+x^6/720) hp.le (by
      intro x hx
      refine ⟨_,_,(Real.hasDerivAt_cos x).neg,
        (((hasDerivAt_pow 2 x).div_const 2).sub
          ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 6 x).div_const 720),?_⟩
      norm_num
      linarith only [Corner.sine_upper hx.1])
  have h2 : s^2 ≤ 10 := by
    linarith only [pow_le_pow_left₀ hp.le (hs.2.trans Real.pi_lt_d2.le) 2]
  norm_num at he
  linarith only [he,mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le 4),pow_nonneg hp.le 4]

theorem sinh_upper (hy : y ∈ Icc 0 (9/5)) :
    Real.sinh y ≤ y+28/100*y^3 := by
  have he := Edge.growth (f := Real.sinh) (g := fun x => x+28/100*x^3) hy.1 (by
    intro x hx
    refine ⟨_,_,Real.hasDerivAt_sinh x,(hasDerivAt_id' x).add
      ((hasDerivAt_pow 3 x).const_mul (28/100)),?_⟩
    norm_num
    linarith only [Arc.cosh_wide (y := x) ⟨hx.1,hx.2.trans hy.2⟩,sq_nonneg x])
  norm_num at he
  linarith only [he]

theorem cosh_upper (hy : y ∈ Icc 0 (9/5)) :
    Real.cosh y-1 ≤ y^2/2+7/100*y^4 := by
  have he := Edge.growth (f := Real.cosh) (g := fun x => x^2/2+7/100*x^4) hy.1 (by
    intro x hx
    refine ⟨_,_,Real.hasDerivAt_cosh x,((hasDerivAt_pow 2 x).div_const _).add
      ((hasDerivAt_pow 4 x).const_mul (7/100)),?_⟩
    norm_num
    linarith only [sinh_upper (y := x) ⟨hx.1,hx.2.trans hy.2⟩])
  simpa using he

theorem square (hc : Arc.Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    (s-graph c 0 s)^2 ≤ 18/1000*s^2 + 49/1000*s^4 := by
  let y := graph c 0 s
  have hp := hs.1
  rcases le_total y s with h|h
  · have hl : s-y ≤ 75/1000*s+155/1000*s^2 := by
      linarith only [(Arc.span hc hs).1,Ceiling.quad hp,sq_nonneg s]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) hl 2,
      sq_nonneg (75/1000*s-155/1000*s^2),sq_nonneg s,sq_nonneg (s^2)]
  have ht : y-s ≤ 131/1000*s := by linarith only [(Arc.box hc hs).2.2.2]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) ht 2,sq_nonneg s,sq_nonneg (s^2)]

theorem leading (hc : Arc.Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    196/100*kernelN s (graph c 0 s) ≤ 2*Real.sinh (graph c 0 s)*s := by
  obtain ⟨hy,hu,_,ht⟩ := Arc.box hc hs
  unfold kernelN
  linarith only [cosh_upper ⟨hy,hu⟩,cos_upper hs,square hc hs,
    mul_le_mul_of_nonneg_right (Flow.hyper hy) hs.1.le,
    mul_le_mul_of_nonneg_right ht (pow_nonneg hy 3),sq_nonneg s,
    sq_nonneg (graph c 0 s),sq_nonneg (s^2),mul_nonneg (pow_nonneg hy 3) hs.1.le]

end
end VortexM2.LongArc
