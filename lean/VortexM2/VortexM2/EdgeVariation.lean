import VortexM2.EdgeDeep

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem derivative (r : ℝ) (hv : 0 < v) :
    Real.sin r * Real.sinh v / (kernelN r v)^2 ≤ 2/v^2 := by
  have hn := kernelN_angle_pos hv.ne' r
  have hx := prod_min (x := 0) hn (by rw [add_zero,sub_zero,sq])
  have h : v^2 ≤ 2*kernelN r v := radial _ _
  rw [div_le_div_iff₀ (sq_pos_of_pos hn) (sq_pos_of_pos hv)]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg v),mul_le_mul_of_nonneg_left h hn.le]

theorem variation (r : ℝ) (hv : 0 < v) (h : v ≤ y) :
    curvature r v ≤ curvature r y + 2*(v⁻¹-y⁻¹) := by
  have hh := growth (f := fun z => -curvature r z) (g := fun z => -2*z⁻¹) h (by
    intro z hz
    have hp := hv.trans_le hz.1
    refine ⟨Real.sin r * Real.sinh z / (kernelN r z)^2,2/z^2,?_,?_,?_⟩
    · convert ((hasDerivAt_const z (Real.sin r)).div ((Real.hasDerivAt_cosh z).sub_const (Real.cos r))
        (kernelN_angle_pos hp.ne' _).ne').neg using 1
      simp only [kernelN]; ring
    · convert (hasDerivAt_inv hp.ne').const_mul (-2:ℝ) using 1
      ring
    · linarith only [derivative r hp])
  linarith only [hh]

theorem distant (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Zone)
    (hv : v ∈ Ioc 0 (8/5)) (he : d ≤ v) :
    gainA r v d ≤ d^2*curvature r v + d^3/4*(v^2)⁻¹ := by
  have hh := growth (f := gainA r v) (g := fun x => x^2*curvature r v + x^4/(4*v^3)) hd.1.le (by
    intro x hx
    refine ⟨_,_,dg r hv.1 x,((hasDerivAt_pow 2 x).mul_const _).add
      ((hasDerivAt_pow 4 x).div_const _),?_⟩
    apply (deep_jump hr hd hx hv).trans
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
end VortexM2.Edge
