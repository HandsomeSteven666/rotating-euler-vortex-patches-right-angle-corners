import VortexM2.ReachGrid
import VortexM2.LensCounts

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open PanelTrace
open VortexM2.Lens (schedule edge edge_mono count)
def slots (i : ℕ) := if i < 582 then 7210 else 2450

theorem after_eleven (hl : 11 ≤ L) : Limit.angle L ≤ 1/3072 := by
  have hp : 12288 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 10 ≤ L-1 by linarith only [hl]))
    rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 10)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_four]

theorem slots_le (hl : L ∈ Icc (1:ℝ) 128) (he : schedule.edge i ≤ L) :
    let q := grid (Limit.angle_phase hl.1)
    q.first.count + q.second.count ≤ slots i := by
  dsimp only
  rw [grid_size,slots]
  by_cases hi : i < 582
  · rw [if_pos hi]
    split <;> decide
  have ha : 11 ≤ L := (show 11 ≤ edge 582 by norm_num [edge]).trans
    ((VortexM2.Lens.edge_mono (le_of_not_gt hi)).trans he)
  rw [if_neg hi,if_pos (after_eleven ha)]

open RootGrid

def sites (L : ℝ) : ℕ :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let q := grid (Limit.angle_phase h.1)
    32*(q.first.count+q.second.count)
  else 0

def workload (m i : ℕ) :=
  ∑ j ∈ Finset.range (count m i),
    sites (locate (schedule.edge i) (schedule.width i) (node (count m i) j))

theorem workload_row (m : ℕ) (hi : i < schedule.count) :
    workload m i ≤ 32*slots i*count m i := by
  have he (j : ℕ) :
      sites (locate (schedule.edge i) (schedule.width i) (node (count m i) j)) ≤ 32*slots i := by
    have hl := locate_mem schedule hi (node_mem (count m i) j)
    have hh := (locate_range (a:=schedule.edge i) (schedule.step i) (node_mem (count m i) j)).1
    rw [sites,dif_pos hl]
    exact Nat.mul_le_mul_left _ (slots_le hl hh)
  exact (Finset.sum_le_sum (s:=Finset.range (count m i)) (fun j _ => he j)).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm])

def tally (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally m n+32*slots n*count m n

theorem workload_bound (m : ℕ) (hn : n ≤ schedule.count) :
    ∑ i ∈ Finset.range n, workload m i ≤ tally m n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Finset.sum_range_succ,tally]
    exact Nat.add_le_add (ih (by omega)) (workload_row m hn)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem totals : tally 2 schedule.count = 29665735680 ∧ tally 3 schedule.count = 27545315840 :=
  by decide +kernel

theorem workload_total :
    (∑ i ∈ Finset.range schedule.count, workload 2 i) +
    (∑ i ∈ Finset.range schedule.count, workload 3 i) ≤ 57211051520 := by
  refine (Nat.add_le_add (workload_bound 2 le_rfl) (workload_bound 3 le_rfl)).trans ?_
  rw [totals.1,totals.2]

end
end VortexM2.Reach
