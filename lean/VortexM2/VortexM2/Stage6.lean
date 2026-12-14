import VortexM2.Stage5
import VortexM2.MotionCenter

/-! The order-three and order-four inputs now test the fixed centers and
quadratures. The ball estimates are established by Motion.variation. -/
namespace VortexM2

theorem strict_all_of_centers (r : Prefix.Rows) (nodes : Nodes.Inputs)
    (e3 : Motion.Inputs3) (e4 : Motion.Inputs4) (cells : MiddleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_cells r nodes e3.full e4.full cells

#check strict_all_of_centers
#check Wedge.strict_ge_nine
#check Edge.existence
#check Motion.variation
#check Motion.Center.full
#check Motion.three
#check Motion.four
#print Prefix.Rows
#print Nodes.Inputs
#print Motion.Inputs3
#print Motion.Inputs4
#print Motion.Center
#print Motion.fixed3
#print Motion.fixed4
#print FiniteCert.Quadrature
#print MiddleCells
#print Edge.Pending
#print axioms Motion.lead_diff
#print axioms Motion.path
#print axioms Motion.variation
#print axioms Motion.Center.full
#print axioms Motion.three
#print axioms Motion.four
#print axioms Wedge.strict_ge_nine
#print axioms Edge.signs
#print axioms Edge.outstanding
#print axioms strict_all_of_centers

end VortexM2
