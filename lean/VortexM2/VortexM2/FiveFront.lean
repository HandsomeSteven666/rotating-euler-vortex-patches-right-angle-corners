import VortexM2.FiveRatio

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def raw (d s y : ℝ) := roof-level+pair d s y -
  Real.log (Real.cosh (roof-y)+Real.cos s) - shift*kernelU s y

theorem weight_gain (hy : 0 < y) (hn : kernelN s y ≤ b) :
    81/100*(1+y/b) ≤ shift*kernelU s y := by
  have hp := kernelN_angle_pos hy.ne' s
  have hb := hp.trans_le hn
  exact mul_le_mul shift_low (add_le_add (le_refl (1:ℝ))
    (div_le_div₀ (Real.sinh_nonneg_iff.mpr hy.le) (Real.self_le_sinh_iff.mpr hy.le) hp hn))
    (by positivity) ((by norm_num : (0:ℝ) ≤ 81/100).trans shift_low)

theorem first_pos (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (hy : y ∈ Ioc 0 level) (hc : 0 ≤ Real.cos s) : raw d s y ≤ 0 := by
  have h := paired (y := y) hd hs (add_pos_of_pos_of_nonneg (Real.cosh_pos (level-y)) hc)
    (by linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos d) hc])
  have hu : Real.cosh (level-y) ≤ Real.cosh (roof-y) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg (sub_nonneg.mpr hy.2),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans inside.2.le))]
    exact sub_le_sub_right inside.2.le _
  have hr := ratio (Real.cosh_pos _) hu ⟨hc,Real.cos_le_one _⟩
  have hg := weight_gain hy.1 (s := s) (b := 17/10)
    ((sub_le_self _ hc).trans (cosh_small ⟨hy.1.le,hy.2⟩))
  have he : roof-level+pair d s y - Real.log (Real.cosh (roof-y)+Real.cos s) ≤
      y-level + 2*Real.log 2 + (level-y)^2/4-1/10 := by
    linear_combination h + hr + logP (level-y) + lower_plus hy.1.le
  apply sub_nonpos.mpr
  apply he.trans
  apply le_trans _ hg
  have ha : y ∈ Icc 0 (11/10) := ⟨hy.1.le,hy.2⟩
  unfold level
  linarith only [ha.1,ha.2,Real.log_two_lt_d9,mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]

theorem first_neg (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (hy : y ∈ Ioc 0 level) (hc : Real.cos s ≤ 0) (h : s ≤ d) : raw d s y ≤ 0 := by
  have hk := (Real.cos_le_cos_of_nonneg_of_le_pi hs.1.1.le hd.2 h).trans hc
  have hh := paired hd hs (Real.cosh_pos (level-y))
    (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hc hk))
  have hn := Real.log_le_log (sub_pos.mpr
    (Real.one_lt_cosh.mpr (sub_pos.mpr (hy.2.trans_lt inside.2)).ne'))
    (show Real.cosh (roof-y)-1 ≤ Real.cosh (roof-y)+Real.cos s by
      linarith only [Real.neg_one_le_cos s])
  have hg := weight_gain hy.1 (s := s) (b := 27/10) (by
    rw [kernelN]
    linarith only [Real.neg_one_le_cos s,cosh_small ⟨hy.1.le,hy.2⟩])
  have he : roof-level+pair d s y - Real.log (Real.cosh (roof-y)+Real.cos s) ≤
      y-level + Real.log 2 + (level-y)^2/2+43/100 := by
    linear_combination hh + hn + logC (level-y) + lower_minus hy.2
  apply sub_nonpos.mpr
  apply he.trans
  apply le_trans _ hg
  have ha : y ∈ Icc 0 (11/10) := ⟨hy.1.le,hy.2⟩
  unfold level
  linarith only [ha.1,ha.2,Real.log_two_lt_d9,mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]

theorem front (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (hy : y ∈ Ioc 0 level) (h : s ≤ d) : raw d s y ≤ 0 := by
  rcases le_total 0 (Real.cos s) with hc|hc
  · exact first_pos hd hs hy hc
  exact first_neg hd hs hy hc h

end
end VortexM2.Five
