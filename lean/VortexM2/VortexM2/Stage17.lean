import VortexM2.Stage16
import VortexM2.PoleNodes

open Set
namespace VortexM2
namespace Pole
open Low FiniteCert

structure Four : Prop where
  lower : ∀ d ∈ Ioo (1/100) (9/10*Real.pi), 114/1000 ≤ |diag 4 center d|
  residual : Angle.Trace 4 c4 (5/10000000000)
  tests : Scalar.Checks M4.mesh_ok 4 center

theorem Four.full (e : Four) : Angle.Four := by
  refine ⟨?_,e.residual,e.tests⟩
  intro d hd
  rcases lt_or_ge d (9/10*Real.pi) with h|h
  · exact e.lower d ⟨hd.1,h⟩
  exact (lower4 (d := d) ⟨h,hd.2⟩).trans (le_abs_self _)

theorem from_four (e : Angle.Four) : Four :=
  ⟨fun d hd => e.lower d ⟨hd.1,by linarith [hd.2,Real.pi_pos]⟩,e.residual,e.tests⟩

end Pole

theorem strict_all_of_pole (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (cells : SharpCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_sharp e2 nodes e3 e4.full cells

#check strict_all_of_pole
#check Pole.angular_floor
#check Pole.cost_coord
#check Pole.strong4
#check Pole.four_knot
#check Sharp.outstanding
#print Pole.CapArc
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print SharpCells
#print Sharp.Pending
#print Sharp.divisor
#print axioms Pole.angular_floor
#print axioms Pole.point
#print axioms Pole.cost_coord
#print axioms Pole.strong4
#print axioms Pole.four_knot
#print axioms Pole.Four.full
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_pole

end VortexM2
