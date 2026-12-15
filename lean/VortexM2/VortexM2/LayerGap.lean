import VortexM2.ContactArcComplete

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

theorem height_gap (hm : 1 ≤ m) (hu : m ≤ 8) (ht : t ∈ Ioc 0 (8/5)) :
    height m t ≤ t-t^2/10 := by
  have hb : (1:ℝ)/4 ≤ 2/(m:ℝ) := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [le_div_iff₀ hm']
    linarith only [show (m:ℝ) ≤ 8 by exact_mod_cast hu]
  have h : (∫ s in (0:ℝ)..t, weight m s) ≤ ∫ s in (0:ℝ)..t, (1-s/5) := by
    apply intervalIntegral.integral_mono_on ht.1.le ((weight_cont m).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_id'.div_const _)).intervalIntegrable _ _)
    intro s hs
    have hp := hs.1
    have hw : weight m s ≤ Real.exp (-(s/4)) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hb hp])
    linarith only [hw,exp_neg_quad_upper (show 0 ≤ s/4 by positivity),
      mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hp]
  rw [weight_integral hm,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((continuous_id'.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,integral_id] at h
  linarith only [h]

def coverExp (x : ℝ) := 1+x+x^2/2+17/100*x^3+7/100*x^4

theorem exp4 (ht : t ∈ Icc 0 (8/5)) : Real.exp t ≤ coverExp t := by
  have he := Edge.growth (f := fun _ => (0:ℝ))
    (g := fun x => Real.exp (-x)*coverExp x) ht.1 (by
    intro x hx
    have hp := hx.1
    have hq := hx.2.trans ht.2
    have hd : HasDerivAt coverExp (1+x+51/100*x^2+28/100*x^3) x := by
      convert (((((hasDerivAt_id' x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).const_mul (17/100))).add
        ((hasDerivAt_pow 4 x).const_mul (7/100))) using 1
      norm_num
      ring
    refine ⟨_,_,hasDerivAt_const x (0:ℝ),((hasDerivAt_id' x).neg.exp.mul hd),?_⟩
    have h : 0 ≤ 1+x+51/100*x^2+28/100*x^3-coverExp x := by
      unfold coverExp
      linarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg hp 3),
        mul_le_mul_of_nonneg_right hq (sq_nonneg x),sq_nonneg x]
    linarith only [mul_nonneg (Real.exp_pos (-x)).le h])
  dsimp only at he
  rw [neg_zero,Real.exp_zero,show coverExp 0 = 1 by norm_num [coverExp],Real.exp_neg] at he
  have hh : 1 ≤ (Real.exp t)⁻¹*coverExp t := by linarith only [he]
  simpa only [mul_one] using (le_inv_mul_iff₀ (Real.exp_pos t)).mp hh

end
end VortexM2.Layer
