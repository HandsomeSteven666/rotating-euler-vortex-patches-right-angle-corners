import VortexM2.LensPhase

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def edge (i : ℕ) : ℝ :=
  if i ≤ 566 then 1+15*i/1132 else 17/2+239*((i:ℝ)-566)/1524

theorem early (hi : i < 566) :
    edge (i+1)-edge i = 15/1132 := by
  rw [edge,edge,if_pos (by omega),if_pos hi.le]
  push_cast
  ring

theorem later (hi : 566 ≤ i) :
    edge i = 17/2+239*((i:ℝ)-566)/1524 := by
  rcases hi.eq_or_lt with he|he
  · rw [← he];norm_num [edge]
  exact if_neg he.not_le

theorem jump (hi : 566 ≤ i) : edge (i+1)-edge i = 239/1524 := by
  rw [later (by omega),later hi]
  push_cast
  ring

theorem edge_mono : Monotone edge := by
  apply monotone_nat_of_le_succ
  intro i
  apply sub_nonneg.mp
  rcases lt_or_ge i 566 with hi|hi
  · rw [early hi];norm_num
  rw [jump hi];norm_num

def schedule : BoundaryLog.Grid 1 128 where
  count := 1328
  edge := edge
  start := by norm_num [edge]
  stop := by norm_num [edge]
  order := edge_mono

theorem width_limit (i : ℕ) : 3/8*schedule.width i < Lens.radius (schedule.edge i) := by
  change 3/8*(edge (i+1)-edge i) < Lens.radius (edge i)
  rcases lt_or_ge i 566 with hi|hi
  · rw [early hi]
    unfold Lens.radius
    split <;> norm_num
  have hh : 17/2 ≤ edge i := by
    have hu : (566:ℝ) ≤ i := by exact_mod_cast hi
    rw [later hi]
    linarith only [hu]
  rw [jump hi,Lens.radius,if_pos hh]
  norm_num

end
end VortexM2.Lens
