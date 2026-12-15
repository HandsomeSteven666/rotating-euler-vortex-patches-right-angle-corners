import VortexM2.Stage13
import VortexM2.LongArcNodes

open Set
namespace VortexM2
namespace LongArc
open Low FiniteCert

/-- The residual is needed on the whole positive interval. The diagonal
estimate only remains above 1/100 for all three low orders. -/
structure Exterior (m : ℕ) (c : List ℚ) (a Y : ℝ) : Prop where
  lower : ∀ d ∈ Ioc (1/100) Real.pi, a ≤ |diag m (graph c 0) d|
  residual : ∀ d ∈ Ioc 0 Real.pi, |traceF m (graph c 0) d| ≤ Y

theorem Exterior.full {m : ℕ} {c : List ℚ} {a Y : ℝ} (e : Exterior m c a Y)
    (h : ∀ d ∈ Domain, a ≤ diag m (graph c 0) d) : Arc.Exterior m c a Y := by
  refine ⟨?_,e.residual⟩
  intro d hd
  rcases le_or_gt d (1/100) with hl|hu
  · exact (h d ⟨by linarith [hd.1],hl⟩).trans (le_abs_self _)
  exact e.lower d ⟨hu,hd.2⟩

structure Three : Prop where
  center : Exterior 3 c3 (88/1000) (24/100000000000)
  tests : Scalar.Checks M3.mesh_ok 3 (graph c3 0)

structure Four : Prop where
  center : Exterior 4 c4 (114/1000) (5/10000000000)
  tests : Scalar.Checks M4.mesh_ok 4 (graph c4 0)

theorem Three.full (h : Three) : Scalar.Three := ⟨h.center.full (fun _ => lower3),h.tests⟩
theorem Four.full (h : Four) : Scalar.Four := ⟨h.center.full (fun _ => lower4),h.tests⟩

end LongArc

theorem strict_all_of_common_exterior (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : LongArc.Three) (e4 : LongArc.Four) (cells : LayerCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_exterior_lower e2 nodes e3.full e4.full cells

#check strict_all_of_common_exterior
#check Ceiling.absolute
#check Ceiling.local_diag
#check LongArc.lower3
#check LongArc.lower4
#check LongArc.three_knot
#check LongArc.four_knot
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print LongArc.Three
#print LongArc.Four
#print LongArc.Exterior
#print LayerCells
#print Layer.Pending
#print axioms Ceiling.absolute
#print axioms Ceiling.local_diag
#print axioms LongArc.lower3
#print axioms LongArc.lower4
#print axioms LongArc.three_knot
#print axioms LongArc.four_knot
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_common_exterior

end VortexM2
