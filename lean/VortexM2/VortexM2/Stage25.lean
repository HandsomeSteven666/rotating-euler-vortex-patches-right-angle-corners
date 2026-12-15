import VortexM2.Stage24
import VortexM2.MeshFinite

namespace VortexM2

theorem strict_ge_four_of_grid (hc : Mesh.Tests) (m : ℕ) (hm : 4 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  strict_ge_four_of_strips (Mesh.strips hc) m hm

theorem strict_all_of_grid (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (hc : Mesh.Tests) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_strips e2 nodes e3 (Mesh.strips hc)

#check strict_ge_five
#check strict_ge_four_of_grid
#check strict_all_of_grid
#check Rim.edge
#check Mesh.angular
#check Mesh.tax_mass
#check Mesh.angularCost_le
#check Mesh.verticalCost_le
#check Mesh.height_error
#check Mesh.tests_grid
#check Mesh.strips
#print Mesh.Tests
#print Mesh.CheckedPair
#print Mesh.total
#print Mesh.inside
#print Mesh.sample
#print Mesh.level
#print Mesh.node
#print Mesh.score
#print Mesh.modes
#print Mesh.sum24
#print axioms strict_ge_five
#print axioms Rim.edge
#print axioms Mesh.strips
#print axioms strict_ge_four_of_grid
#print axioms strict_all_of_grid

end VortexM2
