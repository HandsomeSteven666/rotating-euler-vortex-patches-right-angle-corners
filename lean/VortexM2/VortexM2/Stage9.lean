import VortexM2.Stage8
import VortexM2.CornerInverse

/-! Physical diagonal checks are confined to the explicit exterior
interval at each low order. All quadrature conditions are retained. -/
namespace VortexM2

namespace Corner
open FiniteCert

theorem m2_knot (i : Idx) (hi : i.val < 4) :
    Low.diag 2 Scalar.old (M2.mesh_ok.mesh.point i) ∈ Set.Icc (3/40:ℝ) (2/5) :=
  two_diag ((knots2 i).mpr hi)

theorem m3_knot (i : Idx) (hi : i.val < 18) :
    114/1000 ≤ Low.diag 3 (Low.graph Low.c3 0) (M3.mesh_ok.mesh.point i) :=
  Arc.lower (by decide) Arc.shape3 ((knots3 i).mpr hi)

theorem m4_knot (i : Idx) (hi : i.val < 50) :
    114/1000 ≤ Low.diag 4 (Low.graph Low.c4 0) (M4.mesh_ok.mesh.point i) :=
  Arc.lower (by decide) Arc.shape4 ((knots4 i).mpr hi)

structure Two : Prop where
  outside : Exterior
  tests : Scalar.Checks M2.mesh_ok 2 Scalar.old

theorem Two.full (e : Two) : Scalar.Two := ⟨multiplier e.outside,e.tests⟩

end Corner

theorem strict_all_of_outer_intervals (e2 : Corner.Two) (nodes : Nodes.Inputs)
    (e3 : Scalar.Three) (e4 : Scalar.Four) (cells : MiddleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_scalar e2.full nodes e3 e4 cells

#check strict_all_of_outer_intervals
#check Corner.signed
#check Corner.explicit_point
#check Corner.m2_knot
#check Corner.m3_knot
#check Corner.m4_knot
#check Arc.lower
#check Scalar.sparse
#check Wedge.strict_ge_nine
#print Corner.Zone
#print Corner.stop
#print Corner.Two
#print Corner.Exterior
#print Nodes.Inputs
#print Scalar.Three
#print Scalar.Four
#print Arc.Exterior
#print Arc.test3
#print Arc.test4
#print Scalar.Checks
#print Scalar.NodeTests
#print Scalar.physical
#print MiddleCells
#print Edge.Pending
#print axioms Corner.lower
#print axioms Corner.upper
#print axioms Corner.signed
#print axioms Corner.two_diag
#print axioms Corner.multiplier
#print axioms Corner.explicit_point
#print axioms Corner.m2_knot
#print axioms Corner.m3_knot
#print axioms Corner.m4_knot
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_outer_intervals

end VortexM2
