import VortexM2.Stage47
import VortexM2.HolTrace

namespace VortexM2

theorem strict_all_of_hol_nodes
    (hr : Hol.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Hol.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_density ⟨hr.1, Hol.check2 hr.2⟩ hb ⟨ht.1, Hol.check3 ht.2⟩ hz m hm

#check strict_ge_four
#check strict_all_of_hol_nodes
#check Hol.atan_holo
#check Hol.plane_real
#check Hol.column_holo
#check Hol.column_bound
#check Hol.column_error
#check Hol.local_176
#check Hol.profile_error
#check Hol.energy_bound
#check Hol.stable
#check Hol.check2
#check Hol.check3
#print Hol.Nodes
#print Hol.Trace
#print axioms Hol.local_176
#print axioms Hol.profile_error
#print axioms Hol.check2
#print axioms Hol.check3
#print axioms strict_ge_four
#print axioms strict_all_of_hol_nodes

end VortexM2
