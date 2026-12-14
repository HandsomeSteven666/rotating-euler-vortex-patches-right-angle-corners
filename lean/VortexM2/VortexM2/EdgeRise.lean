import VortexM2.EdgeZone

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem add_cosh (hv : 0 < v) (hx : 0 ≤ x) :
    Real.cosh v+x^2/2+v*x ≤ Real.cosh (v+x) := by
  have h (z : ℝ) (hz : 0 ≤ z) : z ≤ Real.sinh z := by
    linarith only [Flow.hyper hz,pow_nonneg hz 3]
  rw [Real.cosh_add]
  linarith only [mul_le_mul (h v hv.le) (h x hx) hx (hv.le.trans (h v hv.le)),
    mul_le_mul_of_nonneg_left (Wedge.cosh_low x) (Real.cosh_pos v).le,
    mul_le_mul_of_nonneg_right (Real.one_le_cosh v) (sq_nonneg x)]

theorem rise (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Zone) (hv : 0 < v)
    (hx : x ∈ Icc 0 d) (hy : 0 < y) (hc : Real.cosh v+x^2/2 ≤ Real.cosh y) :
    (1-d^2)*(2*x*curvature r y) ≤ jump r v x := by
  have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1,hx.2.trans (small_phase hd).2⟩
  have hh := (pair hr hx' hv).1
  have hj : 0 ≤ jump r v x := sub_nonneg.mpr (Real.log_le_log
    (kernelN_angle_pos hv.ne' _) (by
      rw [← sub_nonneg,diff]
      exact mul_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2))
        (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)))
  have hN : Real.cosh v-Real.cos r*Real.cos x ≤ kernelN r y := by
    unfold kernelN
    linarith only [hc,one_sub_cos_le_quad x,mul_nonneg (sub_nonneg.mpr (Real.cos_le_one r))
      (sub_nonneg.mpr (Real.cos_le_one x))]
  have hs : (1-d^2)*x ≤ Real.sin x := by
    linarith only [sin_cubic_lower hx.1,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx.1 hx.2 2) hx.1,pow_nonneg hx.1 3]
  rw [curvature,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (kernelN_angle_pos hy.ne' _)]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2),
    mul_le_mul_of_nonneg_right hN hj,hh]

theorem base (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Zone) (ht : t ∈ Ioc 0 d)
    (hh : t < y) : -7*d^3 ≤ gainA r (y-t) t - loss r t y := by
  have hv := sub_pos.mpr hh
  have hl : (1-d^2)*loss r t y ≤ gainA r (y-t) t := by
    have he := growth (f := fun x => (1-d^2)*debit r (y-t) x) (g := gainA r (y-t)) ht.1.le (by
      intro x hx
      refine ⟨_,_,(debit_deriv hr hv hx.1).const_mul _,dg r hv x,
        rise hr hd hv ⟨hx.1,hx.2.trans ht.2⟩ (add_pos_of_pos_of_nonneg hv hx.1) ?_⟩
      linarith only [add_cosh hv hx.1,mul_nonneg hv.le hx.1])
    rw [debit_eq hh,mul_sub]
    simpa only [zero_gain,sub_zero] using he
  have hu : loss r t y ≤ 7*d := by
    rw [loss,abs_of_neg (sub_neg.mpr hh),neg_sub]
    have h := (change hr hv (sub_le_self _ ht.1.le)).1
    have he := mul_le_mul ht.2 (jbound hr 0 (ht.1.trans hh)).2
      (jbound hr 0 (ht.1.trans hh)).1 hd.1.le
    linarith only [h,he,mul_nonneg (jbound hr 0 hv).1 ht.1.le,
      mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hd.1.le,hd.1]
  linarith only [hl,mul_le_mul_of_nonneg_left hu (sq_nonneg d)]

end
end VortexM2.Edge
