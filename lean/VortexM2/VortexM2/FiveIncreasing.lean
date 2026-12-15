import VortexM2.FiveSlope

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem d_piece (ha : Real.cos a < 1) (hy : level ≤ y) :
    ∃ z, HasDerivAt (fun u => Real.log (kernelN a (level-u))) z y ∧ slope (y-level) ≤ z := by
  have h := (((Real.hasDerivAt_cosh (level-y)).sub_const (Real.cos a)).log
    (kernelN_ne_of_cos_lt ha (level-y))).comp y ((hasDerivAt_id' y).const_sub level)
  refine ⟨_,h,?_⟩
  simp only [mul_neg,mul_one,← neg_div,← Real.sinh_neg,neg_sub]
  apply div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hy))
    (sub_pos.mpr (ha.trans_le (Real.one_le_cosh _)))
  rw [← Real.cosh_neg (level-y),neg_sub]
  linarith only [Real.neg_one_le_cos a]

theorem d_cap (s : ℝ) (hy : y < roof) :
    ∃ z, HasDerivAt (fun u => Real.log (Real.cosh (roof-u)+Real.cos s)) z y ∧
      slope (roof-y) ≤ -z := by
  have hp : 0 < Real.cosh (roof-y)+Real.cos s := by
    linarith only [Real.one_lt_cosh.mpr (sub_pos.mpr hy).ne',Real.neg_one_le_cos s]
  have h := (((Real.hasDerivAt_cosh (roof-y)).add_const (Real.cos s)).log hp.ne').comp y
    ((hasDerivAt_id' y).const_sub roof)
  refine ⟨_,h,?_⟩
  simp only [mul_neg,mul_one,neg_neg]
  exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hy.le)) hp
    (add_le_add (le_refl _) (Real.cos_le_one _))

theorem raw_increasing (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) :
    MonotoneOn (raw d s) (Ico level roof) := by
  obtain ⟨ha,hl,hr⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have h (y : ℝ) (hy : y ∈ Ico level roof) : ∃ z, HasDerivAt (raw d s) z y ∧ 0 ≤ z := by
    obtain ⟨u,hu,h₁⟩ := d_piece hl hy.1
    obtain ⟨v,hv,h₂⟩ := d_piece hr hy.1
    obtain ⟨w,hw,h₃⟩ := d_cap s hy.2
    have h₄ := (kernelU_deriv_source s y (kernelN_ne_of_cos_lt ha y)).const_mul shift
    refine ⟨_,(((((hu.add hv).div_const 2).const_add (roof-level)).sub hw).sub h₄),?_⟩
    linarith only [h₁,h₂,h₃,u_slope hy.1 s,two_slopes ⟨hy.1,hy.2.le⟩]
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro y hy
    obtain ⟨_,he,_⟩ := h y hy
    exact he.continuousAt.continuousWithinAt
  · intro y hy
    obtain ⟨_,he,_⟩ := h y (interior_subset hy)
    exact he.differentiableAt.differentiableWithinAt
  intro y hy
  obtain ⟨_,he,hu⟩ := h y (interior_subset hy)
  rwa [he.deriv]

end
end VortexM2.Five
