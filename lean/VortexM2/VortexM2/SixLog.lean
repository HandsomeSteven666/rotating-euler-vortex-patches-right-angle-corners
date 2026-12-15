import VortexM2.SixRefund
import VortexM2.EdgeDebit

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def margin (x : ℝ) := x - 3/10*x^2 - Real.log (1+x)

theorem dmarg (hx : -1 < x) :
    HasDerivAt margin (x*(2-3*x)/(5*(1+x))) x := by
  have h : 0 < 1+x := by linarith
  convert ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul (3/10 : ℝ))).sub
    (((hasDerivAt_id' x).const_add 1).log h.ne') using 1
  field_simp
  ring

theorem log_quad (ha : -1 < x) (hb : x ≤ 1) :
    Real.log (1+x) ≤ x - 3/10*x^2 := by
  apply sub_nonneg.mp
  change 0 ≤ margin x
  have h0 : margin 0 = 0 := by simp [margin]
  have h1 : 0 ≤ margin 1 := by
    norm_num [margin]
    linarith [Real.log_two_lt_d9]
  rcases le_total x 0 with h|h
  · have he := Edge.growth (f := margin) (g := fun _ => 0) h (by
      intro t ht
      have hp := ha.trans_le ht.1
      refine ⟨_,_,dmarg hp,hasDerivAt_const _ _,?_⟩
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ht.2 (by linarith [ht.2])) (by linarith))
    linarith
  rcases le_total x (2/3) with hu|hu
  · have he := Edge.growth (f := fun _ => 0) (g := margin) h (by
      intro t ht
      refine ⟨_,_,hasDerivAt_const _ _,dmarg (by linarith [ht.1]),?_⟩
      exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2,hu])) (by linarith [ht.1]))
    linarith
  have he := Edge.growth (f := margin) (g := fun _ => 0) hb (by
    intro t ht
    refine ⟨_,_,dmarg (ha.trans_le ht.1),hasDerivAt_const _ _,?_⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.1]))
        (by linarith [ht.1]))
  linarith

theorem scaled_log (ha : a < Real.cosh v) (hb : -Real.cosh v ≤ a) :
    Real.log (Real.cosh v-a) ≤ Real.log (Real.cosh v) - a*sec v - 3/10*(a*sec v)^2 := by
  have hc := Real.cosh_pos v
  have hh := log_quad (x := -a/Real.cosh v) (by rw [lt_div_iff₀ hc]; linarith)
    (by rw [div_le_iff₀ hc]; linarith)
  rw [show 1+ -a/Real.cosh v = (Real.cosh v-a)/Real.cosh v by field_simp;ring,
    Real.log_div (sub_pos.mpr ha).ne' hc.ne'] at hh
  rw [show -a/Real.cosh v = -(a*sec v) by unfold sec;ring] at hh
  linarith only [hh]

end
end VortexM2.Six
