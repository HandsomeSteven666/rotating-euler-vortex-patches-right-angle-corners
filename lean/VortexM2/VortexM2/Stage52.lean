import VortexM2.Stage51
import VortexM2.MomentsTrace

namespace VortexM2

theorem strict_all_of_moments
    (hr : Moments.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Moments.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_quadrature (Moments.trace2 hr) hb (Moments.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_moments
#check Moments.area_cell
#check Moments.edge_cell
#check Moments.total_error
#check Moments.fixedA_bound
#check Moments.fixedB_bound
#check Moments.budget
#check Moments.Bounds.nodes
#print Moments.total
#print Moments.fixedA
#print Moments.fixedB
#print Moments.model
#print Moments.Nodes
#print Moments.Trace
#print axioms Moments.fixedA_bound
#print axioms Moments.fixedB_bound
#print axioms Moments.trace2
#print axioms Moments.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_moments

end VortexM2
