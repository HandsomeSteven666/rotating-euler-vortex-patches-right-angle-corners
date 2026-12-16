import VortexM2.Stage68
import VortexM2.BoundaryLogShared
import VortexM2.BatchUpTo75
import VortexM2.BoxesTo8

namespace VortexM2

theorem strict_all_of_shared
    (hr : BoundaryLog.SharedBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N8)
    (hs : ∀ j, 75 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.SharedBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N8)
    (hu : ∀ j, 75 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second75
      ⟨BoundaryLog.shared_two (Boxes.close2N8 hc) hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N8 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third75
      ⟨BoundaryLog.shared_three (Boxes.close3N8 hd) ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N8 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.common_eq
#check BoundaryLog.full_area
#check BoundaryLog.initial
#check BoundaryLog.gain_bounds
#check BoundaryLog.enclosure
#check BoundaryLog.split_area
#check BoundaryLog.shared_two
#check BoundaryLog.shared_three
#check Batch.second75
#check Batch.third75
#check Boxes.head2N8
#check Boxes.head3N8
#check strict_all_of_shared
#print axioms strict_ge_four
#print axioms BoundaryLog.common_eq
#print axioms BoundaryLog.full_area
#print axioms BoundaryLog.initial
#print axioms BoundaryLog.gain_bounds
#print axioms BoundaryLog.enclosure
#print axioms BoundaryLog.split_area
#print axioms BoundaryLog.shared_two
#print axioms BoundaryLog.shared_three
#print axioms Batch.second75
#print axioms Batch.third75
#print axioms Boxes.head2N8
#print axioms Boxes.head3N8
#print axioms strict_all_of_shared

end VortexM2
