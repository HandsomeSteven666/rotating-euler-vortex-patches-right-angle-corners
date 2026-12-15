import VortexM2.Stage12
import VortexM2.CeilingNodes

open Set
namespace VortexM2
namespace Ceiling
open Scalar FiniteCert

/-- Only the lower bound on the exterior remains for the old diagonal. -/
def Exterior : Prop := ∀ d ∈ Ioc (1/100) Real.pi, 57/2500 ≤ |Low.diag 2 old d|

theorem close_two (h : Exterior) : Corner.Exterior := by
  intro d hd
  have hp : d ∈ Ioc 0 Real.pi := ⟨Corner.stop_zone.1.trans hd.1,hd.2⟩
  refine ⟨?_,absolute hp⟩
  rw [boundary_two,← show Low.diag 2 old d =
      Sector.boundary 2 old d (old d)/(d*endpointWeight d) by rw [Low.diag,if_neg hp.1.ne']]
  rcases le_or_gt d (1/100) with hx|hx
  · exact le_trans (by norm_num : (57:ℝ)/2500 ≤ 1/40)
      ((local_diag (d := d) ⟨hp.1,hx⟩).1.trans (le_abs_self _))
  exact h d ⟨hx,hp.2⟩

structure Two : Prop where
  lower : Exterior
  tests : Scalar.Checks M2.mesh_ok 2 old

theorem Two.full (e : Two) : Corner.Two := ⟨close_two e.lower,e.tests⟩

end Ceiling

theorem strict_all_of_exterior_lower (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Scalar.Three) (e4 : Scalar.Four) (cells : LayerCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_layers e2.full nodes e3 e4 cells

#check strict_all_of_exterior_lower
#check Ceiling.absolute
#check Ceiling.local_diag
#check Ceiling.two_knot
#check Ceiling.all_upper
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Scalar.Three
#print Scalar.Four
#print LayerCells
#print Layer.Pending
#print axioms Ceiling.absolute
#print axioms Ceiling.local_diag
#print axioms Ceiling.two_knot
#print axioms Ceiling.all_upper
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_exterior_lower

end VortexM2
