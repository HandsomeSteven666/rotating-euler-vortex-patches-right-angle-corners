import VortexM2.ContactArcTargets

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

open Wall in
theorem wall_fifth (hs : s ∈ Ioc 0 (1/100)) : 77/100*s ≤ Cell.bot 5 s := by
  have hp := hs.1
  have h : s ∈ Ioc 0 Real.pi := ⟨hp,by linarith [hs.2,Real.pi_gt_three]⟩
  have h0 := (half_pos hp).le.trans (qrange ⟨hp.le,h.2⟩).1
  rw [Cell.bot,evalL _ ⟨hp.le,h.2⟩,Wall.base,bump]
  rcases le_total s (1/800) with h8|h8
  · have hl := Wall.lower fifth (by decide) (by decide)
      (z := centerZ s) (by norm_num; exact z8 h h8)
    norm_num at hl
    have hq := qfrac hp.le (r := 999/1000) (by linarith [Real.pi_gt_three])
    linarith only [mul_le_mul_of_nonneg_left hl h0,min_le_left s (cut (config 5)),hq,hp]
  have he : cut (config 5) = 1/10000 := by norm_num [cut,config,box5]
  have hq := qfrac hp.le (r := 99/100) (by linarith [Real.pi_gt_three,hs.2])
  linarith only [mul_le_mul_of_nonneg_left ((Wall.bounds 5).localL _ (z6 h hs.2)) h0,
    (min_le_right s (cut (config 5))).trans he.le,hq,h8]

open Wall in
theorem wall_middle (m : ℕ) (hs : s ∈ Ioc 0 (28/100)) : 74/100*s ≤ Cell.bot m s := by
  rcases le_or_gt s (1/100) with hu|hu
  · unfold Cell.bot
    linarith only [(local_cone (Wall.bounds m) ⟨hs.1,hu⟩).1]
  have hp := hs.1
  have h : s ∈ Ioc 0 Real.pi := ⟨hp,by linarith [hs.2,Real.pi_gt_three]⟩
  have h0 := (half_pos hp).le.trans (qrange ⟨hp.le,h.2⟩).1
  have hex : Real.exp (3/2) ≤ 5 := by
    have hl := pow_le_pow_left₀ (Real.exp_pos _).le exp_one 3
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*1 = 3/2+3/2 by norm_num,Real.exp_add] at hl
    nlinarith
  have hz := zbound h (by norm_num : (0:ℝ)<5/2) (by
    rw [show (1:ℝ)-5/2 = -(3/2) by norm_num,Real.exp_neg,← one_div]
    exact le_trans (b := 1/5) (by linarith [hs.2]) (one_div_le_one_div_of_le (Real.exp_pos _) hex))
  have hl := Wall.lower (poly_checks m).2.2.2 (by decide) (by decide)
    (z := centerZ s) (by norm_num at hz ⊢; exact hz)
  norm_num at hl
  have hq := qfrac hp.le (r := 95/100) (by linarith [Real.pi_gt_three,hs.2])
  rw [Cell.bot,evalL _ ⟨hp.le,h.2⟩,Wall.base,bump]
  linarith only [mul_le_mul_of_nonneg_left hl h0,hq,hu,
    (min_le_right s (cut (config m))).trans (Wall.bounds m).range.2]

open Wall in
theorem wall_half (m : ℕ) (hs : s ∈ Ioc 0 1) : 1/2*s ≤ Cell.bot m s := by
  rcases le_or_gt s (1/100) with hu|hu
  · unfold Cell.bot
    linarith only [(local_cone (Wall.bounds m) ⟨hs.1,hu⟩).1,hs.1]
  have h : s ∈ Icc 0 Real.pi := ⟨hs.1.le,by linarith [hs.2,Real.pi_gt_three]⟩
  have h0 := (half_pos hs.1).le.trans (qrange h).1
  have hq := qfrac hs.1.le (r := 5/6) (by linarith [Real.pi_gt_three,hs.2])
  rw [Cell.bot,evalL _ h,Wall.base,bump]
  linarith only [mul_le_mul_of_nonneg_left ((Wall.bounds m).low _ (zrange h)) h0,hq,hu,
    (min_le_right s (cut (config m))).trans (Wall.bounds m).range.2]

end
end VortexM2.ContactArc
