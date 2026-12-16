import VortexM2.LensCounts

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

open VortexM2.Lens (edge edge_mono schedule size)
theorem after_5 (hl : 5 ≤ L) : Limit.angle L ≤ 1/2^4 := by
  have hp : 51 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 4 ≤ L-1 by linarith only [hl]))
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 4)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem after_58 (hl : 58 ≤ L) : Limit.angle L ≤ 1/2^80 := by
  have hp : 16/5*2^80 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 57 ≤ L-1 by linarith only [hl]))
    rw [show (57:ℝ) = (57:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 57)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem no_secondary_logs (hi : 302 ≤ i) (hh : schedule.edge i ≤ L) :
    Limit.angle L ≤ 1/16 := by
  have hu : 5 ≤ L := (show 5 ≤ edge 302 by norm_num [edge]).trans ((edge_mono hi).trans hh)
  exact (after_5 hu).trans (by norm_num)

theorem no_secondary_terms (hi : 882 ≤ i) (hh : schedule.edge i ≤ L) :
    Limit.angle L ≤ 1/2^80 :=
  after_58 ((show 58 ≤ edge 882 by norm_num [edge]).trans ((edge_mono hi).trans hh))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem reduced :
    (size 2 schedule.count - size 2 302) + (size 3 schedule.count - size 3 302) = 470086 ∧
    (size 2 schedule.count - size 2 882) + (size 3 schedule.count - size 3 882) = 308918 :=
  by decide +kernel

end
end VortexM2.Wing
