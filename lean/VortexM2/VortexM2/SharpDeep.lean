import VortexM2.SharpCost

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

abbrev Span := Ioc (0:ℝ) (1/1000)
abbrev High (d t : ℝ) := t ∈ Icc (11/10*d) (121/100*d)

theorem phase (hd : d ∈ Span) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith [hd.2,Real.pi_gt_three]⟩

theorem bounds (hd : d ∈ Span) (ht : High d t) :
    0 < t ∧ d ≤ t ∧ t+d ≤ endY ∧ t+d ≤ 8/5 := by
  unfold endY
  have h := hd.1
  have hu := hd.2
  have hl := ht.1
  have hh := ht.2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem deep_angle (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Span)
    (hx : x ∈ Icc 0 d) (hv : v ∈ Ioc 0 (8/5)) :
    jump r v x ≤ 2*x*curvature r v + x^3/v^3 := by
  obtain ⟨g,hg,he,hu,_⟩ := (Edge.pair hr ⟨hx.1,hx.2.trans (phase hd).2⟩ hv.1).2
  have h := prod_ratio hg he ⟨hx.1,by linarith [hd.2,hx.2]⟩ hv
  have hn := kn hr hv.1
  have h1 := mul_le_mul_of_nonneg_right h hn
  have hx0 := hx.1
  have hv0 := hv.1
  have h2 : 0 ≤ x*(x/v)^2 := by positivity
  have hi := mul_le_mul_of_nonneg_left (frac hr hv.1) h2
  rw [show x*(x/v)^2*(1/v)=x^3/v^3 by ring] at hi
  rw [show kernelN r v * curvature r v = Real.sin r from
    mul_div_cancel₀ _ (kernelN_angle_pos hv.1.ne' _).ne'] at h1
  apply le_of_mul_le_mul_left _ hg
  linarith only [hu,mul_le_mul_of_nonneg_left (sin_up hx.1)
    (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2),
    mul_le_mul_of_nonneg_right h1 hx.1,mul_le_mul_of_nonneg_left hi hg.le]

theorem remote_gain (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Span)
    (hv : v ∈ Ioc 0 (8/5)) (he : d ≤ v) :
    gainA r v d ≤ d^2*curvature r v + d^3/4*(v^2)⁻¹ := by
  have hh := growth (f := gainA r v) (g := fun x => x^2*curvature r v + x^4/(4*v^3)) hd.1.le (by
    intro x hx
    refine ⟨_,_,dg r hv.1 x,((hasDerivAt_pow 2 x).mul_const _).add
      ((hasDerivAt_pow 4 x).div_const _),?_⟩
    apply (deep_angle hr hd hx hv).trans
    norm_num
    exact le_of_eq (by rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]))
  simp only [zero_gain,zero_pow,Ne,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_div,add_zero,sub_zero] at hh
  have hv' := hv.1
  have hp := hd.1
  have hs : d^4/(4*v^3) ≤ d^3/4*(v^2)⁻¹ := by
    rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg hp.le 3) (sq_nonneg v))]
  linarith only [hh,hs]

end
end VortexM2.Sharp
