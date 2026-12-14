import VortexM2.TipCompare

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

abbrev InWall (m : ℕ) (s y : ℝ) := y ∈ Icc (Cell.bot m s) (Cell.top m s)

theorem box (hy : InWall m s y) : y ∈ Icc 0 (8/5) :=
  ⟨((Cell.walls m).low s).trans hy.1,hy.2.trans ((Cell.walls m).high s)⟩

theorem near (hs : s ∈ Ioc 0 (1/100)) (hy : InWall m s y) :
    37/50*s ≤ y ∧ y ≤ 63/50*s ∧ y ≤ 1/50 := by
  have h := Wall.local_cone (Wall.bounds m) hs
  have e : y ≤ 63/50*s := hy.2.trans h.2
  exact ⟨h.1.trans hy.1,e,by linarith [hs.2]⟩

theorem middle (hs : s ∈ Ioc (1/100) (2/5)) (hy : InWall m s y) :
    s/2 ≤ y ∧ y ≤ 7/5*s ∧ y ≤ 14/25 := by
  have hs' : s ∈ Ioc 0 Real.pi :=
    ⟨by linarith [hs.1],by linarith [Real.pi_gt_three,hs.2]⟩
  have hu := hy.2.trans ((Cell.walls m).upper s hs')
  refine ⟨le_trans ?_ hy.1,hu,by linarith [hs.2]⟩
  have hl : s ∈ Icc 0 Real.pi := ⟨hs'.1.le,hs'.2⟩
  have hq := Wall.qfrac hl.1 (r := 9/10) (by linarith [hs.2,Real.pi_gt_three])
  have hw := Wall.bounds m
  have he := mul_le_mul_of_nonneg_left (hw.low _ (Wall.zrange hl))
    (show 0 ≤ centerA s by linarith [hs'.1])
  rw [Cell.bot,Wall.evalL _ hl,Wall.base,Wall.bump]
  linarith only [he,hq,hs.1,(min_le_right s (Wall.cut (Wall.config m))).trans hw.range.2]

theorem small_den (hs : s ∈ Ioc 0 (1/100)) (hy : InWall m s y) :
    77/100*s^2 ≤ kernelN s y ∧ kernelN s y ≤ 501/1000*(s^2+y^2) := by
  obtain ⟨hl,_,ht⟩ := near hs hy
  have hh := hs.1
  unfold kernelN
  constructor
  · linarith only [Wedge.cosh_low y,cos_small hs,pow_le_pow_left₀ (by positivity) hl 2,sq_nonneg s]
  · linarith only [cosh_small ⟨(box hy).1,ht⟩,one_sub_cos_le_quad s,sq_nonneg s]

theorem rate (hm : 5 ≤ m) : 2/(m:ℝ) ≤ 2/5 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (show (5:ℝ) ≤ m by exact_mod_cast hm)

theorem weight_box (hm : 5 ≤ m) (hy : InWall m s y) :
    1/2 ≤ weight m y ∧ weight m y ≤ 1 ∧ 1-2/5*y ≤ weight m y := by
  have hi := mul_le_mul_of_nonneg_right (rate hm) (box hy).1
  have hu : Real.exp (2/(m:ℝ)*y) ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
      (by linarith only [hi,(box hy).2,two_thirds_lt_log_two])
  unfold weight
  rw [neg_mul]
  refine ⟨?_,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (box hy).1)),?_⟩
  · rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hu
  · linarith only [hi,Real.add_one_le_exp (-(2/(m:ℝ)*y))]

end
end VortexM2.Tip
