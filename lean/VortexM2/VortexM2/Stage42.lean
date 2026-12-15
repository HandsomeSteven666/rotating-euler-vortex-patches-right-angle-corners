import VortexM2.Stage41
import VortexM2.BridgeSum

namespace VortexM2
namespace Bridge

theorem trace2 (h : Trace 2 P2 initialNewtonProfile residualCap (10^16)) : Dozen.Trace :=
  trace frame2 (Or.inl rfl) h (fun _ => Limit.small2)

theorem trace3 (h : Trace 3 P3 Solo.F (24/100000000000) (10^13)) : Ridge.Trace3 :=
  trace frame3 (Or.inr rfl) h (fun _ => Limit.small3)

end Bridge

theorem strict_all_of_bridge (hr : Bridge.Trace 2 Bridge.P2 initialNewtonProfile residualCap (10^16))
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Bridge.Trace 3 Bridge.P3 Solo.F (24/100000000000) (10^13))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_ranges (Limit.trace2.mpr (Bridge.trace2 hr)) hb
    (Limit.trace3.mpr (Bridge.trace3 ht)) hz m hm

#check strict_ge_four
#check strict_all_of_bridge
#check Bridge.window_eq
#check Bridge.edge_close
#check Bridge.integrated_edge
#check Bridge.shift_diff
#check Bridge.code_error
#check Bridge.divergence
#check Bridge.reduction
#check Bridge.trace2
#check Bridge.trace3
#print Bridge.R
#print Bridge.scalar
#print Bridge.window
#print Bridge.Trace
#print axioms Bridge.reduction
#print axioms Bridge.trace2
#print axioms Bridge.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_bridge

end VortexM2
