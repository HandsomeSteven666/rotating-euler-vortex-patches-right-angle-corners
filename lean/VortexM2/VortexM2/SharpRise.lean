import VortexM2.SharpDeep

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem jump_compare (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Span) (hv : 0 < v)
    (hx : x ∈ Icc 0 d) (hy : 0 < y) (hc : Real.cosh v+x^2/2 ≤ Real.cosh y) :
    (1-d^2)*(2*x*curvature r y) ≤ jump r v x := by
  have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1,hx.2.trans (phase hd).2⟩
  have hh := (Edge.pair hr hx' hv).1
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

theorem debit_compare (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Span) (ht : t ∈ Ioc 0 d)
    (hh : t < y) : -7*d^3 ≤ gainA r (y-t) t - loss r t y := by
  have hv := sub_pos.mpr hh
  have hl : (1-d^2)*loss r t y ≤ gainA r (y-t) t := by
    have he := growth (f := fun x => (1-d^2)*debit r (y-t) x) (g := gainA r (y-t)) ht.1.le (by
      intro x hx
      refine ⟨_,_,(debit_deriv hr hv hx.1).const_mul _,dg r hv x,
        jump_compare hr hd hv ⟨hx.1,hx.2.trans ht.2⟩ (add_pos_of_pos_of_nonneg hv hx.1) ?_⟩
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


abbrev LowRange (d t : ℝ) := t ∈ Icc (37/50*d) (81/100*d)

theorem short_height (hd : d ∈ Span) (ht : LowRange d t) : t ∈ Ioc 0 d :=
  ⟨by linarith [ht.1,hd.1],by linarith [ht.2,hd.1]⟩

theorem positive_gap (hd : d ∈ Span) (ht : LowRange d t) (hy : start d ≤ y)
    (hr : r ∈ Icc 0 Real.pi) :
    (1-d^2)*(d^2-t^2)*curvature r y ≤ gainA r (y-t) d - gainA r (y-t) t := by
  unfold start at hy
  have hp := hd.1
  have ht' := short_height hd ht
  have hv : 0 < y-t := by linarith [ht'.2]
  let f (x : ℝ) := (1-d^2)*x^2*curvature r y
  have h : f d - f t ≤ gainA r (y-t) d - gainA r (y-t) t := by
    apply low_gain r hv ht'.2
    intro x hx
    have hx' := ht'.1.le.trans hx.1
    have he : Real.cosh (y-t)+x^2/2 ≤ Real.cosh y := by
      have hh : d^2 ≤ 2*y*t-t^2 := by
        linarith only [sq_nonneg d,
          mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left ht.1 hp.le,mul_le_mul_of_nonneg_left hy ht'.1.le]
      have h1 := add_cosh hv ht'.1.le
      rw [sub_add_cancel] at h1
      linarith only [h1,hh,pow_le_pow_left₀ hx' hx.2 2]
    refine ⟨_,jump_compare hr hd hv ⟨hx',hx.2⟩ (by linarith) he,?_⟩
    convert (((hasDerivAt_pow 2 x).const_mul (1-d^2)).mul_const (curvature r y)) using 1
    norm_num
    ring
  unfold f at h
  linarith only [h]

end
end VortexM2.Sharp
