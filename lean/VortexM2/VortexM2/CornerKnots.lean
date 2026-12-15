import VortexM2.CornerGridAngle

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

open FiniteCert

def Covered (g : HatMesh) (n : ℕ) (t : ℝ) : Prop :=
  ∀ i : Idx, (g.point i : ℝ) ∈ Ioc 0 t ↔ i.val < n

theorem point_pos (g : HatMesh) (i : Idx) : 0 < (g.point i : ℝ) := by
  apply lt_of_le_of_ne (g.point i).2.1
  intro he
  have h := g.at_point i
  rw [← he,hatCoord_zero] at h
  exact (g.inc i i.isLt).not_le (h.symm.le.trans (left_range g i.isLt).1)

theorem coverage {g : HatMesh} {n : ℕ} (hn : n < 128) (ht : t ∈ Icc 0 Real.pi)
    (h : hatCoord t ∈ Ioo (g.knot n) (g.knot (n+1))) : Covered g n t := by
  intro i
  constructor
  · intro hx
    by_contra! ha
    have hu := Scalar.monotone.monotoneOn (g.point i).2 ht hx.2
    rw [g.at_point] at hu
    exact h.2.not_le ((g.mono (Nat.succ_le_succ ha) i.isLt).trans hu)
  intro hi
  have he := (g.mono hi hn.le).trans_lt h.1
  rw [← g.at_point] at he
  exact ⟨point_pos g i,(Scalar.monotone.lt_iff_lt (g.point i).2 ht).mp he |>.le⟩

def acc (w : Array ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, w.getD j 0

theorem from_width {D : Data} {w : Array ℤ} (G : Grid D w) {n : ℕ} (hn : n < 128)
    (ht : t ∈ Icc 0 Real.pi) (h : hatCoord t ∈ Ioo a b) (l r : ℤ)
    (he : acc w n ≤ l ∧ r ≤ acc w (n+1))
    (hl : (l:ℝ)/10^18 ≤ a) (hr : b ≤ (r:ℝ)/10^18) : Covered G.mesh n t := by
  apply coverage hn ht
  have h1 : (acc w n:ℝ) ≤ (l:ℝ) := by exact_mod_cast he.1
  have h2 : (r:ℝ) ≤ (acc w (n+1):ℝ) := by exact_mod_cast he.2
  change (acc w n:ℝ)/10^18 < hatCoord t ∧ hatCoord t < (acc w (n+1):ℝ)/10^18
  exact ⟨by linarith only [h1,hl,h.1],by linarith only [h2,hr,h.2]⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem knots2 : Covered M2.mesh_ok.mesh 4 stop :=
  from_width _ (by decide) ⟨stop_zone.1.le,(Arc.phase (inner stop_zone)).2⟩ range2
    93300000000000000 100000000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem knots3 : Covered M3.mesh_ok.mesh 18 (1/10000) :=
  from_width _ (by decide) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ range34
    197560000000000000 200000000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem knots4 : Covered M4.mesh_ok.mesh 50 (1/10000) :=
  from_width _ (by decide) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ range34
    197560000000000000 200000000000000000 (by decide +kernel) (by norm_num) (by norm_num)

#print axioms knots2
#print axioms knots3
#print axioms knots4

end
end VortexM2.Corner
