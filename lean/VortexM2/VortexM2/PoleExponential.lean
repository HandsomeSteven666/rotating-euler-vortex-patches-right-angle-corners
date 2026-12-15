import VortexM2.PoleProfile

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def P2 (x : ℝ) := 1-x+x^2/2
def P3 (x : ℝ) := P2 x-x^3/6
def P4 (x : ℝ) := P3 x+x^4/24
def P5 (x : ℝ) := P4 x-x^5/120

theorem p2 (hx : 0 ≤ x) : Real.exp (-x) ≤ P2 x := by
  exact exp_neg_quad_upper hx

theorem p3 (hx : 0 ≤ x) : P3 x ≤ Real.exp (-x) := by
  have h := Edge.growth (f := P3) (g := fun t => Real.exp (-t)) hx (by
    intro t ht
    refine ⟨_,_,(((hasDerivAt_id' t).const_sub 1).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6),
        (hasDerivAt_id' t).neg.exp,?_⟩
    have e := p2 ht.1
    norm_num [P2] at e ⊢
    linarith only [e])
  simpa [P3,P2] using h

theorem p4 (hx : 0 ≤ x) : Real.exp (-x) ≤ P4 x := by
  have h := Edge.growth (f := fun t => Real.exp (-t)) (g := P4) hx (by
    intro t ht
    refine ⟨_,_,(hasDerivAt_id' t).neg.exp,((((hasDerivAt_id' t).const_sub 1).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24),?_⟩
    have e := p3 ht.1
    norm_num [P3,P2] at e ⊢
    linarith only [e])
  simpa [P4,P3,P2] using h

theorem p5 (hx : 0 ≤ x) : P5 x ≤ Real.exp (-x) := by
  have h := Edge.growth (f := P5) (g := fun t => Real.exp (-t)) hx (by
    intro t ht
    refine ⟨_,_,(((((hasDerivAt_id' t).const_sub 1).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120),
      (hasDerivAt_id' t).neg.exp,?_⟩
    have e := p4 ht.1
    norm_num [P4,P3,P2] at e ⊢
    linarith only [e])
  simpa [P5,P4,P3,P2] using h

def light (x : ℝ) := 482/1000+315/1000*x^2+114/1000*x^4+88/1000*x^6
def heavy (x : ℝ) := 4855/10000+321/1000*x^2+125/1000*x^4+69/1000*x^6
def left (x : ℝ) := 31415/40000*(1-x^2)*lo x
def right (x : ℝ) := 31416/40000*(1-x^2)*hi x

end
end VortexM2.Pole
