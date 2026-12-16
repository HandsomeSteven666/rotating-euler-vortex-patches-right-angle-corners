import VortexM2.LensSlots

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open RootGrid

def sites (L : ℝ) : ℕ :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let q := grid (Limit.angle_phase h.1) (height_floor h.2)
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
theorem totals : tally 2 schedule.count = 183245715520 ∧ tally 3 schedule.count = 166705056000 :=
  by decide +kernel

theorem workload_total :
    (∑ i ∈ Finset.range schedule.count, workload 2 i) +
    (∑ i ∈ Finset.range schedule.count, workload 3 i) ≤ 349950771520 := by
  refine (Nat.add_le_add (workload_bound 2 le_rfl) (workload_bound 3 le_rfl)).trans ?_
  rw [totals.1,totals.2]

end
end VortexM2.Lens
