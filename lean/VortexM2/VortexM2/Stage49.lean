import VortexM2.Stage48
import VortexM2.FarQuadTrace

namespace VortexM2

theorem strict_all_of_far_quadrature
    (hr : FarQuad.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : FarQuad.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_hol_nodes (FarQuad.trace2 hr) hb (FarQuad.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_far_quadrature
#check FarQuad.gauss
#check FarQuad.layer_holo
#check FarQuad.layer_le
#check FarQuad.cancel
#check FarQuad.core_real
#check FarQuad.segment
#check FarQuad.tail
#check FarQuad.budget
#print FarQuad.rule
#print FarQuad.quadrature
#print FarQuad.model
#print FarQuad.Nodes
#print FarQuad.Trace
#print axioms FarQuad.segment
#print axioms FarQuad.tail
#print axioms FarQuad.trace2
#print axioms FarQuad.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_far_quadrature

end VortexM2
