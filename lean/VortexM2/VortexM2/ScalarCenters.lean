import VortexM2.ScalarInterior
import VortexM2.ArcCenter

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

open Low

theorem rows_center {m : ℕ} {c : List ℚ} {a Y B : ℝ} {G : Grid d w}
    (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (e : Estimates m c a Y B)
    (h : Tests G (physical m (graph c 0))) : Quadrature G (T hm hc ha e) := by
  have hg := profile hc mem
  have hi := physical_int (by omega : 1 ≤ m) hg.cont.measurable (cap hg (tight hc mem))
  exact h.rows hi fun f x => physical_row m (graph c 0) x f

structure Three : Prop where
  center : Arc.test3
  tests : Checks M3.mesh_ok 3 (graph c3 0)

structure Four : Prop where
  center : Arc.test4
  tests : Checks M4.mesh_ok 4 (graph c4 0)

theorem Three.full (h : Three) : Arc.Inputs3 :=
  ⟨h.center,rows_center (by decide) c3_sum (by norm_num)
    (Motion.three_estimates (Arc.center3 h.center)) h.tests.full⟩

theorem Four.full (h : Four) : Arc.Inputs4 :=
  ⟨h.center,rows_center (by decide) c4_sum (by norm_num)
    (Motion.four_estimates (Arc.center4 h.center)) h.tests.full⟩

#print axioms Three.full
#print axioms Four.full

end
end VortexM2.Scalar
