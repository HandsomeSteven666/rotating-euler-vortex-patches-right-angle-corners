import VortexM2.ReachBudget
import VortexM2.CanopyShort

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open PanelTrace RootGrid
open VortexM2.Lens (schedule count)

theorem lookup_nodes (hi : 1010 ≤ i) (r₀ : ℕ → ℤ) (m j : ℕ) (F : ℝ → ℝ)
    (hl : 1 ≤ locate (schedule.edge i) (schedule.width i) (node (count m i) j)) :
    let L := locate (schedule.edge i) (schedule.width i) (node (count m i) j)
    shortValue r₀ m F L hl = lookup r₀ L := by
  have ha := (locate_range (a:=schedule.edge i) (schedule.step i) (node_mem (count m i) j)).1
  have hb := (show 78 ≤ VortexM2.Lens.edge 1010 by norm_num [VortexM2.Lens.edge]).trans
    ((VortexM2.Lens.edge_mono hi).trans ha)
  dsimp only
  rw [shortValue,if_pos hb]

def preparation := 112*32*(first.count+second.count)
def workload (m n p : ℕ) := p + ∑ i ∈ Finset.range n, Reach.workload m i

theorem preparation_size : preparation = 8780800 := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem prefix_tallies : Reach.tally 2 1010 = 20172279680 ∧ Reach.tally 3 1010 = 18326103040 :=
  by decide +kernel

private theorem combine_totals (n p : ℕ) (hn : n ≤ schedule.count)
    (h : Reach.tally 2 n = 20172279680 ∧ Reach.tally 3 n = 18326103040)
    (hp : p = 8780800) : workload 2 n p + workload 3 n p ≤ 38515944320 := by
  have h2 := Reach.workload_bound 2 hn
  have h3 := Reach.workload_bound 3 hn
  unfold workload
  omega

theorem workload_total :
    workload 2 1010 preparation + workload 3 1010 preparation ≤ 38515944320 :=
  combine_totals 1010 preparation (by decide) prefix_tallies preparation_size

end
end VortexM2.Canopy
