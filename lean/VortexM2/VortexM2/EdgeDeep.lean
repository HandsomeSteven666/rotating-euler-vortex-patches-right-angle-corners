import VortexM2.EdgeLog

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem cs {g u : ℝ} (hg : 0 < g) (he : g^2=a^2+b^2) :
    a + u*b ≤ (1+u^2/2)*g := by
  have h : (a+u*b)^2 ≤ ((1+u^2/2)*g)^2 := by
    linarith only [sq_nonneg (u*a-b),sq_nonneg (u^2*g),
      congrArg (fun z => (1+u^2)*z) he]
  have hn : 0 < (1+u^2/2)*g := by positivity
  nlinarith only [h,hn]

theorem cosh_ratio (hv : v ∈ Ioc 0 (8/5)) : v*Real.cosh v ≤ 19/10*Real.sinh v := by
  have h : v^2 ≤ 64/25 := by nlinarith [hv.1,hv.2]
  have hp := sh hv.1
  have h' := hv.1.trans_le hp
  have h2 : (v*Real.cosh v)^2 ≤ (19/10*Real.sinh v)^2 := by
    linarith only [congrArg (fun z => v^2*z) (Real.cosh_sq_sub_sinh_sq v),
      mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sinh v)),
      pow_le_pow_left₀ hv.1.le hp 2,sq_nonneg (Real.sinh v)]
  nlinarith only [h2,h']

theorem prod_ratio {g : ℝ} (hg : 0 < g) (he : g^2 = kernelN (r+x) v * kernelN (r-x) v)
    (hx : x ∈ Icc 0 (1/50)) (hv : v ∈ Ioc 0 (8/5)) :
    kernelN r v ≤ (1+(x/v)^2/2)*g := by
  have hh := cs (u := x/v) hg (he.trans (product r x v).1)
  apply le_trans _ hh
  have h : v*Real.cosh v*(1-Real.cos x) ≤ x*(Real.sinh v*Real.sin x) := by
    have hs : 0 ≤ Real.sinh v := hv.1.le.trans (sh hv.1)
    linarith only [mul_le_mul (cosh_ratio hv) (one_sub_cos_le_quad x)
      (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity),
      mul_le_mul_of_nonneg_left (sin_short hx) (mul_nonneg hx.1 hs),
      mul_nonneg hs (sq_nonneg x)]
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hv.1,kernelN]
  linarith only [h]

theorem deep_jump (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Zone)
    (hx : x ∈ Icc 0 d) (hv : v ∈ Ioc 0 (8/5)) :
    jump r v x ≤ 2*x*curvature r v + x^3/v^3 := by
  obtain ⟨g,hg,he,hu,_⟩ := (pair hr ⟨hx.1,hx.2.trans (small_phase hd).2⟩ hv.1).2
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

end
end VortexM2.Edge
