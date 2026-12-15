import VortexM2.RimLoss

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem covers (ha : Edge a) (hb : Edge b) (hy : RegularY y)
    (hr : r ∈ rangeAt a b y) : weight 4 y * Fourth.balance a b y r ≤ bound b y := by
  have hw := Vertical.wpos 4 y
  unfold rangeAt at hr
  unfold bound
  rcases lt_or_gt_of_ne hy.2.2.1.symm with h|h
  · rw [if_pos h] at hr
    have hv : y ≤ high := h.le.trans (by norm_num [low,high])
    rw [indicator_of_not_mem (show y ∉ Ioc high roof from fun he => he.1.not_le hv),
      indicator_of_not_mem (show y ∉ Ioc low high from fun he => he.1.not_le h.le),sub_zero,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hw.le (bottom ha hb hy h ⟨hr.1,hr.2.trans ha.2⟩)
  rw [if_neg (not_lt.mpr h.le)] at hr
  rcases lt_or_gt_of_ne hy.2.2.2.symm with k|k
  · rw [if_pos k] at hr
    rw [indicator_of_not_mem (show y ∉ Ioc high roof from fun he => he.1.not_le k.le),
      indicator_of_mem (show y ∈ Ioc low high from ⟨h,k.le⟩),zero_sub]
    have hu := suffix_bound a b (r := r) hy (hr.2.trans hb.2)
      (fun _ hs => point_mid ha hb ⟨ha.1.trans (hr.1.trans hs.1),hs.2⟩ hy ⟨h.le,k.le⟩)
    have hh := wHigh.1.trans (Vertical.wanti (by decide : 1 ≤ 4) k.le)
    refine (mul_le_mul_of_nonneg_left hu hw.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hr.2.trans hb.2)),hr.2]
  rw [if_neg (not_lt.mpr k.le)] at hr
  rw [indicator_of_mem (show y ∈ Ioc high roof from ⟨k,hy.2.1.le⟩),
    indicator_of_not_mem (show y ∉ Ioc low high from fun he => k.not_le he.2),sub_zero]
  have hu := suffix_bound a b (r := r) hy hr.2
    (fun _ hs => point_last ha hb ⟨hb.1.trans (hr.1.trans hs.1),hs.2⟩ hy k.le)
  refine (mul_le_mul_of_nonneg_left hu hw.le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (wLoss k.le hy.2.1) (sub_nonneg.mpr hr.2)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hr.1 _) (loss_pos k.le hy.2.1))

theorem regular : ∀ᵐ y ∂heightMeasure roof, RegularY y := by
  have hn (t : ℝ) : ∀ᵐ y ∂heightMeasure roof, y ≠ t := ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hn roof,hn low,hn high,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 roof) measurableSet_Ioc]
    with y hr hx hz h
  exact ⟨h.1,lt_of_le_of_ne h.2 hr,hx.symm,hz.symm⟩

end
end VortexM2.Rim
