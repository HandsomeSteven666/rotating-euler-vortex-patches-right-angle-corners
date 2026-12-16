import VortexM2.LensModels

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog

def slots (i : ℕ) := if i < 576 then 70560 else if i < 633 then 9800 else 8330

theorem after_ten (hl : 10 ≤ L) : Limit.angle L ≤ 1/1024 := by
  have hp : 4096 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 9 ≤ L-1 by linarith only [hl]))
    rw [show (9:ℝ) = (9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 9)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_four]

theorem after_nineteen (hl : 19 ≤ L) : Limit.angle L ≤ 1/2^24 := by
  have hp : 54000000 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 18 ≤ L-1 by linarith only [hl]))
    rw [show (18:ℝ) = (18:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 18)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem slots_le (hl : L ∈ Icc (1:ℝ) 128) (he : schedule.edge i ≤ L) :
    let q := grid (Limit.angle_phase hl.1) (height_floor hl.2)
    q.first.count + q.second.count ≤ slots i := by
  dsimp only
  by_cases hh : Limit.angle L ≤ 1/2^24
  · rw [count_small _ _ hh]
    unfold slots;split_ifs <;> decide
  rw [grid,if_neg hh]
  rcases lt_or_ge i 576 with hi|hi
  · rw [slots,if_pos hi]
    exact (adaptive_count _ _).2
  have ha : 10 ≤ L := (show 10 ≤ edge 576 by norm_num [edge]).trans ((edge_mono hi).trans he)
  have hb : i < 633 := by
    by_contra! hv
    have h1 : 19 ≤ L :=
      (show 19 ≤ edge 633 by norm_num [edge]).trans ((edge_mono hv).trans he)
    exact hh (after_nineteen h1)
  rw [slots,if_neg (not_lt.mpr hi),if_pos hb,(adaptive_count _ _).1,BoundaryLog.rate,if_pos (after_ten ha),
    if_pos (lt_of_not_ge hh).le]

end
end VortexM2.Lens
