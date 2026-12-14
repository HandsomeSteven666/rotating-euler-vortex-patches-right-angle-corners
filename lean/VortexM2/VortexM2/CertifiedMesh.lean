import VortexM2.HatInterpolation
import VortexM2.RealRows
import VortexM2.PackedM2
import VortexM2.PackedM3
import VortexM2.PackedM4

namespace VortexM2.FiniteCert
noncomputable section

theorem M2.real : RealBounds M2.d (4/1000) (204/10) (805/1000) (8527/10000) := by
  apply M2.checked.real <;> norm_num [M2.b]
theorem M3.real : RealBounds M3.d (3/10000) (3632/1000) (596/1000) (77/100) := by
  apply M3.checked.real <;> norm_num [M3.b]
theorem M4.real : RealBounds M4.d (7/10000) (3138/1000) (55/100) (715/1000) := by
  apply M4.checked.real <;> norm_num [M4.b]

def knotOf (widths : Array ℤ) (k : ℕ) : ℝ :=
  ((∑ j ∈ Finset.range k, widths.getD j 0 : ℤ) : ℝ) / 10^18

theorem knotOf_succ (widths : Array ℤ) (k : ℕ) :
    knotOf widths (k+1) = knotOf widths k + (widths.getD k 0 : ℝ) / 10^18 := by
  rw [knotOf, knotOf, Finset.sum_range_succ, Int.cast_add, add_div]

structure Grid (d : Data) (widths : Array ℤ) : Prop where
  len : widths.size = 128
  total : widths.toList.sum = 10^18
  cells : (List.range 128).all (gridAt d widths) = true

variable {d : Data} {w : Array ℤ}
theorem Grid.at_cell (g : Grid d w) {k : ℕ} (hk : k < 128) :
    0 < w.getD k 0 ∧ 0 ≤ w.getD (k+1) 0 ∧
    0 < d.envelope.getD k 0 ∧ d.envelope.getD k 0 ≤ 300000 ∧
    0 ≤ d.weights.getD k 0 ∧ d.weights.getD k 0 ≤ 300000 ∧
    w.getD k 0 * d.envelope.getD k 0 + w.getD (k+1) 0 * d.envelope.getD (k+1) 0 ≤
      (w.getD k 0 + w.getD (k+1) 0) * d.weights.getD k 0 ∧
    0 ≤ d.radii.getD k 0 ∧ 0 ≤ d.delta.getD k 0 := by
  have h := List.all_eq_true.mp g.cells k (List.mem_range.mpr hk)
  simpa only [gridAt,decide_eq_true_eq] using h

def Grid.mesh (g : Grid d w) : HatMesh where
  knot := knotOf w
  start := by simp [knotOf]
  stop := by
    have h := g.total
    rw [asRange w 0 g.len, sumMap] at h
    rw [knotOf,h]; norm_num
  inc k hk := by
    rw [knotOf_succ]
    exact lt_add_of_pos_right _ (div_pos (by exact_mod_cast (g.at_cell hk).1) (by norm_num))

theorem Grid.height_le (g : Grid d w) {i : ℕ} (hi : i < 128) :
    0 ≤ height d i ∧ height d i ≤ 3/10 := by
  obtain ⟨_,_,hp,hm,_⟩ := g.at_cell hi
  unfold FiniteCert.height
  have ha : (0:ℝ) < d.envelope.getD i 0 := by exact_mod_cast hp
  have hb : (d.envelope.getD i 0 : ℝ) ≤ 300000 := by exact_mod_cast hm
  constructor
  · exact div_nonneg ha.le (by norm_num)
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<10^6)]
    exact hb.trans (by norm_num)

theorem Grid.hat_average (g : Grid d w) (i : Idx) :
    (g.mesh.knot (i.val+1) - g.mesh.knot i.val) * height d i.val +
    (g.mesh.knot (i.val+2) - g.mesh.knot (i.val+1)) * height d (i.val+1) ≤
      (g.mesh.knot (i.val+2) - g.mesh.knot i.val) * weight d i := by
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := g.at_cell i.isLt
  have ht : (w.getD i 0 : ℝ) * d.envelope.getD i 0 +
      w.getD (i.val+1) 0 * (d.envelope.getD (i.val+1) 0 : ℝ) ≤
      (w.getD i 0 + (w.getD (i.val+1) 0 : ℝ)) * d.weights.getD i 0 := by exact_mod_cast hh
  simp only [Grid.mesh, FiniteCert.height,weight,show i.val+2 = i.val+1+1 from rfl,
    knotOf_succ]
  linarith only [ht]

set_option maxRecDepth 4096 in
theorem M2.mesh_ok : Grid M2.d M2.widths := ⟨M2.grid.1,by decide +kernel,M2.grid.2⟩
set_option maxRecDepth 4096 in
theorem M3.mesh_ok : Grid M3.d M3.widths := ⟨M3.grid.1,by decide +kernel,M3.grid.2⟩
set_option maxRecDepth 4096 in
theorem M4.mesh_ok : Grid M4.d M4.widths := ⟨M4.grid.1,by decide +kernel,M4.grid.2⟩

#print axioms M2.real
#print axioms M3.real
#print axioms M4.real
#print axioms M2.mesh_ok
#print axioms Grid.hat_average
end
end VortexM2.FiniteCert
