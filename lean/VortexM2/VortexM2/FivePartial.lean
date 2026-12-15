import VortexM2.FiveTail

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Probe (tax wp tax_cont)

theorem partial_tax (hy : y ∈ Ioc 0 edge) (ha : a ∈ Icc 0 width) :
    (∫ s in (0:ℝ)..a, tax (offset y) y s) ≤ 4*width*cover y := by
  rcases le_total (y*width) a with h|h
  · exact upper_tax hy h ha.2
  have hw := mul_nonneg hy.1.le wp.le
  have he (x : ℝ) (hx : 0 ≤ x) (h : x ≤ y*width) :
      (∫ s in (0:ℝ)..x, tax (offset y) y s) = x*(4*(offset y-Real.log y)) := by
    calc
      _ = ∫ _ in (0:ℝ)..x, 4*(offset y-Real.log y) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx]
        intro s hs
        rw [tax,max_eq_left ((div_le_iff₀ wp).mpr (hs.2.trans h))]
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [he a ha.1 h]
  rcases le_total (4*(offset y-Real.log y)) 0 with hu|hu
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.1 hu).trans
      (mul_nonneg (mul_nonneg (by norm_num) wp.le) (cover_pos hy.2))
  apply (mul_le_mul_of_nonneg_right h hu).trans
  rw [← he _ hw le_rfl]
  exact upper_tax hy le_rfl (mul_le_of_le_one_left wp.le (hy.2.trans (by norm_num [edge])))

theorem miss {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (ht : gate ≤ t) (hy : 0 < y) (hne : t ≠ y) :
    -(∫ s in (0:ℝ)..r, kernelW Real.pi t s y) ≤
      if y ≤ edge then 4*width*cover y else 0 := by
  let f (s : ℝ) := kernelW Real.pi t s y
  have hi : Continuous f := kernelW_angle_continuous _ _ _ hy hne
  have hw : 0 < width := by unfold width; positivity
  split
  · rename_i h
    let a := min r width
    have ha : 0 ≤ a := le_min hr.1 hw.le
    have har : a ≤ r := min_le_left _ _
    have haw : a ≤ width := min_le_right _ _
    have he : 0 ≤ ∫ s in a..r, f s := by
      rcases le_total r width with h|h
      · simp [a,min_eq_left h]
      have he : a = width := min_eq_right h
      apply intervalIntegral.integral_nonneg har
      exact fun s hs => positive_region ht hy hne ⟨ha.trans hs.1,hs.2.trans hr.2⟩
        (Or.inl (he.symm.trans_le hs.1))
    have i := (tax_cont (offset y) hy).intervalIntegrable (μ := volume)
    have hb := intervalIntegral.integral_mono_on ha
      (hi.neg.intervalIntegrable _ _) (i _ _) (fun x hx => tax_point ht ⟨hy,h⟩
        ⟨hx.1,hx.2.trans haw⟩)
    have hu := partial_tax ⟨hy,h⟩ (show a ∈ Icc 0 width from ⟨ha,haw⟩)
    rw [intervalIntegral.integral_neg] at hb
    change -(∫ s in (0:ℝ)..r, f s) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ a)
      (hi.intervalIntegrable a _)]
    linarith only [hb,hu,he]
  · rename_i h
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hr.1
      (fun s hs => positive_region ht hy hne ⟨hs.1,hs.2.trans hr.2⟩ (Or.inr (lt_of_not_ge h).le)))

end
end VortexM2.Five
