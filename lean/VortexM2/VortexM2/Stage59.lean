import VortexM2.Stage58
import VortexM2.BatchFirst

namespace VortexM2

theorem strict_all_of_batch
    (hr : Batch.Pending2 3)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Batch.Pending3 3)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight (Batch.rest2 Batch.second3 hr) hb
    (Batch.rest3 Batch.third3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_batch
#check Batch.accepted
#check Batch.second3
#check Batch.third3
#print Batch.Pending2
#print Batch.Pending3
#print axioms Batch.piece_eq
#print axioms Batch.second3
#print axioms Batch.third3
#print axioms strict_ge_four
#print axioms strict_all_of_batch

end VortexM2
