import VortexM2.Stage60
import VortexM2.BatchUpTo26

namespace VortexM2

theorem strict_all_of_prefix26
    (hr : Batch.Pending2 26)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Batch.Pending3 26)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight (Batch.rest2 Batch.second26 hr) hb
    (Batch.rest3 Batch.third26 ht) hz m hm

#check strict_ge_four
#check Batch.second26
#check Batch.third26
#check strict_all_of_prefix26
#print axioms strict_ge_four
#print axioms Batch.second26
#print axioms Batch.third26
#print axioms strict_all_of_prefix26

end VortexM2
