import VortexM2.Stage14
import VortexM2.AngleComplete
import VortexM2.AngleTrace

open Set
namespace VortexM2
namespace Angle
open Low FiniteCert

structure Three : Prop where
  lower : ∀ d ∈ Ioc (1/100) Real.pi, 88/1000 ≤ |diag 3 (graph c3 0) d|
  residual : Trace 3 c3 (24/100000000000)
  tests : Scalar.Checks M3.mesh_ok 3 (graph c3 0)

structure Four : Prop where
  lower : ∀ d ∈ Ioc (1/100) Real.pi, 114/1000 ≤ |diag 4 (graph c4 0) d|
  residual : Trace 4 c4 (5/10000000000)
  tests : Scalar.Checks M4.mesh_ok 4 (graph c4 0)

theorem Three.full (e : Three) : LongArc.Three :=
  ⟨⟨e.lower,e.residual.full Arc.shape3⟩,e.tests⟩

theorem Four.full (e : Four) : LongArc.Four :=
  ⟨⟨e.lower,e.residual.full Arc.shape4⟩,e.tests⟩

theorem from_three (e : LongArc.Three) : Three :=
  ⟨e.center.lower,fun d hd => .inl (e.center.residual d hd),e.tests⟩

theorem from_four (e : LongArc.Four) : Four :=
  ⟨e.center.lower,fun d hd => .inl (e.center.residual d hd),e.tests⟩

end Angle

def AngleCells : Prop := ∀ m : ℕ, 5 ≤ m → m ≤ 8 → Angle.Pending m

theorem angle_cells_of_layers (h : LayerCells) : AngleCells :=
  fun m hm hu => Angle.previous (h m hm hu)

theorem strict_ge_five_of_angles (cells : AngleCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt m 8 with h|h
  · exact Angle.existence hm h (cells m hm h)
  exact Wedge.strict_ge_nine m h

theorem strict_all_of_angles (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Angle.Four) (cells : AngleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_angles cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    exact Low.strict34 e3.full.full.full.full.full e4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check strict_all_of_angles
#check Angle.base_compiled
#check Angle.horizontal_error
#check Angle.budget
#check Angle.reduction
#check Angle.trace_fixed
#check Angle.Trace.fixed
#check Angle.low_rule
#check Angle.high_rule
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Angle.Four
#print Angle.Trace
#print AngleCells
#print Angle.Pending
#print Angle.PairBounds
#print Angle.Positive
#print Angle.Lower
#print Angle.Upper
#print axioms Angle.checked
#print axioms Angle.base_compiled
#print axioms Angle.reduction
#print axioms Angle.trace_fixed
#print axioms Angle.existence
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_angles

end VortexM2
