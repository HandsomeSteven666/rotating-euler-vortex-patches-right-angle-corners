import VortexM2.SixLog

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem blend (hx : x ∈ Icc 0 1) (hb : b ∈ Ico 0 1) :
    x^2*Real.log (1-b)-x*(1-x)*b ≤ Real.log (1-x*b) := by
  have h := Edge.growth (f := fun a => x^2*Real.log (1-a) - x*(1-x)*a)
    (g := fun a => Real.log (1-x*a)) hb.1 (by
      intro t ht
      have hp : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hb.2)
      have hq : 0 < 1-x*t := sub_pos.mpr
        ((mul_le_of_le_one_left ht.1 hx.2).trans_lt (ht.2.trans_lt hb.2))
      refine ⟨_,_,((((hasDerivAt_id' t).const_sub 1).log hp.ne').const_mul (x^2)).sub
        ((hasDerivAt_id' t).const_mul _),
        ((((hasDerivAt_id' t).const_mul x).const_sub 1).log hq.ne'),?_⟩
      field_simp
      rw [div_le_div_iff₀ hp hq]
      linarith only [mul_nonneg (sq_nonneg (x*t)) (sub_nonneg.mpr hx.2)])
  simpa using h

theorem frac (hx : x < Real.cosh v) :
    Real.log (1-x*sec v) = Real.log (Real.cosh v-x)-Real.log (Real.cosh v) := by
  have hc := Real.cosh_pos v
  rw [← Real.log_div (sub_pos.mpr hx).ne' hc.ne']
  congr 1
  unfold sec
  field_simp

theorem denominator (hv : 0 < v) (hx : x ∈ Icc 0 1) :
    x^2 * Real.log (kernelN 0 v) + (1-x^2)*Real.log (Real.cosh v) -
      x*(1-x)*sec v ≤ Real.log (Real.cosh v-x) := by
  have hp := Real.one_lt_cosh.mpr hv.ne'
  have h := blend hx (show sec v ∈ Ico 0 1 from
    ⟨(sec_pos _).le,(div_lt_one (Real.cosh_pos _)).mpr hp⟩)
  rw [frac (hx.2.trans_lt hp),← one_mul (sec v),frac hp] at h
  rw [kernelN,Real.cos_zero]
  linarith only [h]

end
end VortexM2.Six
