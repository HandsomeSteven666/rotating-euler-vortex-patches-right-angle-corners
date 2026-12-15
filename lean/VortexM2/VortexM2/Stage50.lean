import VortexM2.Stage49
import VortexM2.NearQuadTrace

namespace VortexM2

theorem strict_all_of_quadrature
    (hr : NearQuad.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : NearQuad.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_far_quadrature (NearQuad.trace2 hr) hb (NearQuad.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_quadrature
#check NearQuad.atan_holo
#check NearQuad.Region.log_product
#check NearQuad.inputs
#check NearQuad.column_holo
#check NearQuad.segment
#check NearQuad.assembled
#check NearQuad.combined
#print NearQuad.total
#print NearQuad.localSum
#print NearQuad.evaluate
#print NearQuad.model
#print NearQuad.Nodes
#print NearQuad.Trace
#print axioms NearQuad.assembled
#print axioms NearQuad.combined
#print axioms NearQuad.trace2
#print axioms NearQuad.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_quadrature

end VortexM2
