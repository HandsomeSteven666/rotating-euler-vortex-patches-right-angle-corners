import VortexM2.Stage6
import VortexM2.ArcCenter

/-! The two fixed centers have a certified signed diagonal lower bound
on the positive endpoint interval. The exterior tests are explicit. -/
namespace VortexM2

theorem strict_all_of_exterior (r : Prefix.Rows) (nodes : Nodes.Inputs)
    (e3 : Arc.Inputs3) (e4 : Arc.Inputs4) (cells : MiddleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_centers r nodes e3.full e4.full cells

#check strict_all_of_exterior
#check Wedge.strict_ge_nine
#check Edge.existence
#check Arc.shape3
#check Arc.shape4
#check Arc.lower
#check Arc.lower3
#check Arc.lower4
#check Arc.three
#check Arc.four
#print Prefix.Rows
#print Nodes.Inputs
#print Arc.Inner
#print Arc.Exterior
#print Arc.test3
#print Arc.test4
#print Arc.Inputs3
#print Arc.Inputs4
#print FiniteCert.Quadrature
#print MiddleCells
#print Edge.Pending
#print axioms Arc.shape3
#print axioms Arc.shape4
#print axioms Arc.price_near
#print axioms Arc.gap
#print axioms Arc.total
#print axioms Arc.lower
#print axioms Arc.lower3
#print axioms Arc.lower4
#print axioms Arc.three
#print axioms Arc.four
#print axioms Wedge.strict_ge_nine
#print axioms Edge.outstanding
#print axioms strict_all_of_exterior

end VortexM2
