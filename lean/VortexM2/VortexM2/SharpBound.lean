import VortexM2.SharpOrigin

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def quartic (u : ℝ) := 353/100-628/100*u+566/100*u^2-3/2*u^4

theorem crest_bound (hv : v ∈ Near) : crestValue v ≤ quartic v := by
  have h := growth (f := crestValue) (g := quartic) hv.1 (by
    intro x hx
    have he : x ∈ Near := ⟨hx.1,hx.2.trans hv.2⟩
    refine ⟨_,-(628/100) + 1132/100*x-6*x^3,crest_deriv he,?_,?_⟩
    · unfold quartic
      convert (((((hasDerivAt_id' x).const_mul (628/100)).const_sub (353/100)).add
        ((hasDerivAt_pow 2 x).const_mul (566/100))).sub
        ((hasDerivAt_pow 4 x).const_mul (3/2))) using 1
      norm_num
      ring
    exact first_bound he)
  unfold quartic at *
  linarith only [h,at_zero]

def cut (d : ℝ) := 3/5*d
def envelope (d v : ℝ) := if v ≤ cut d then d*quartic (v/d) else d^2*v⁻¹

theorem envelope_ok (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) (hv : 0 < v) :
    gainA r v d ≤ envelope d v := by
  unfold envelope
  split
  next h =>
    refine (gain_le hr hv hd).trans ?_
    rw [rescale _ hv hd.1]
    have h0 := div_pos hv hd.1
    have he : v/d ∈ Near := ⟨h0.le,(div_le_iff₀ hd.1).mpr h⟩
    apply mul_le_mul_of_nonneg_left _ hd.1.le
    exact (peak_le (div_nonneg hr.1 hd.1.le) h0).trans ((crest_eq he h0).symm.le.trans
      (crest_bound he))
  rw [← div_eq_mul_inv]
  exact mild hr hd hv

theorem weighted (m : ℕ) (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (hv : 0 < v) (hy : 0 ≤ y) : weight m y*gainA r v d ≤ envelope d v :=
  (mul_le_of_le_one_left (sub_nonneg.mpr (maximum hr ⟨hd.1.le,hd.2⟩ hv))
    (weight_le m hy)).trans (envelope_ok hr hd hv)

#print axioms envelope_ok

end
end VortexM2.Sharp
