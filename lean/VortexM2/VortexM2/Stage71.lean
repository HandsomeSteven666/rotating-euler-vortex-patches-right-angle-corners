import VortexM2.Stage70
import VortexM2.BoundaryLogLogSafety
import VortexM2.BatchUpTo91
import VortexM2.BoxesTo11

namespace VortexM2

theorem strict_all_of_compact
    (hr : BoundaryLog.CompactBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N11)
    (hs : ∀ j, 91 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.CompactBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N11)
    (hu : ∀ j, 91 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second91
      ⟨BoundaryLog.compact_two (Boxes.close2N11 hc) hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N11 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third91
      ⟨BoundaryLog.compact_three (Boxes.close3N11 hd) ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N11 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.short_bound
#check BoundaryLog.removed
#check BoundaryLog.clearance
#check BoundaryLog.band_floor
#check BoundaryLog.band_accuracy
#check BoundaryLog.compact_error
#check BoundaryLog.compact_two
#check BoundaryLog.compact_three
#check Batch.second91
#check Batch.third91
#check Boxes.head2N11
#check Boxes.head3N11
#check strict_all_of_compact
#print axioms strict_ge_four
#print axioms BoundaryLog.short_bound
#print axioms BoundaryLog.removed
#print axioms BoundaryLog.clearance
#print axioms BoundaryLog.band_floor
#print axioms BoundaryLog.band_accuracy
#print axioms BoundaryLog.compact_error
#print axioms BoundaryLog.compact_two
#print axioms BoundaryLog.compact_three
#print axioms Batch.second91
#print axioms Batch.third91
#print axioms Boxes.head2N11
#print axioms Boxes.head3N11
#print axioms strict_all_of_compact

end VortexM2
