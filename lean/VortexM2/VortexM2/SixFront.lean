import VortexM2.SixKernel

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem log_trivial (ha : Real.cos a < 1) (y : ℝ) :
    Real.log (kernelN a (level-y)) ≤ Real.log (Real.cosh (y-level)) + Real.log 2 := by
  rw [kernelN,← Real.cosh_neg (level-y),neg_sub,
    ← Real.log_mul (Real.cosh_pos _).ne' (by norm_num : (2:ℝ) ≠ 0)]
  have h := Real.one_le_cosh (y-level)
  exact Real.log_le_log (sub_pos.mpr (ha.trans_le h)) (by linarith [Real.neg_one_le_cos a])

theorem front (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (h : s ≤ d)
    (hy : y ∈ Ioo 0 level) : raw d s y ≤ 0 := by
  have he := mul_le_mul_of_nonneg_left (Arch.U_min s hy.1) shift_nonneg
  have hx : y ∈ Icc 0 level := ⟨hy.1.le,hy.2.le⟩
  rw [raw]
  rcases le_total 0 (Real.cos s) with hc|hc
  · obtain ⟨_,hl,hr⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
    have ht : calm y ≤ -7/10 := (calm_le y).trans (below false hx)
    have hb := Real.log_le_log (Real.cosh_pos (roof-y)) (le_add_of_nonneg_right hc)
    rw [calm] at ht
    rw [pair]
    have hn : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    linear_combination he + hb + ht + (log_trivial hl y)/2 + (log_trivial hr y)/2 + hn
  have hk := (Real.cos_le_cos_of_nonneg_of_le_pi hs.1.1.le hd.2 h).trans hc
  have hh := (first_order hd hs y).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hk (neg_nonneg.mpr hc)) (sec_pos _).le))
  have ht : price true y ≤ 0 := below true hx
  have hb : Real.log (kernelN 0 (roof-y)) ≤ Real.log (Real.cosh (roof-y)+Real.cos s) := by
    apply Real.log_le_log (Barrier.Nzero (hy.2.trans gap))
    rw [kernelN,Real.cos_zero]
    linarith only [Real.neg_one_le_cos s]
  simp only [price,if_true] at ht
  linarith! only [he,hh,ht,hb]

end
end VortexM2.Six
