import VortexM2.Stage69
import VortexM2.BoundaryLogBands
import VortexM2.BatchUpTo83
import VortexM2.BoxesTo9

namespace VortexM2

theorem strict_all_of_modes
    (hr : BoundaryLog.ModeBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N9)
    (hs : ∀ j, 83 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.ModeBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N9)
    (hu : ∀ j, 83 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second83
      ⟨BoundaryLog.shared_two (Boxes.close2N9 hc) ((BoundaryLog.modes_iff le_rfl Bridge.frame2).mp hr),
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N9 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third83
      ⟨BoundaryLog.shared_three (Boxes.close3N9 hd) ((BoundaryLog.modes_iff (by decide : 2 ≤ 3) Bridge.frame3).mp ht),
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N9 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.far_modes
#check BoundaryLog.unit_bound
#check BoundaryLog.modes_le
#check BoundaryLog.combine_eq
#check BoundaryLog.recycle_bound
#check BoundaryLog.stitch
#check BoundaryLog.long_zero
#check BoundaryLog.separated
#check BoundaryLog.modes_iff
#check Batch.second83
#check Batch.third83
#check Boxes.head2N9
#check Boxes.head3N9
#check strict_all_of_modes
#print axioms strict_ge_four
#print axioms BoundaryLog.far_modes
#print axioms BoundaryLog.unit_bound
#print axioms BoundaryLog.modes_le
#print axioms BoundaryLog.combine_eq
#print axioms BoundaryLog.recycle_bound
#print axioms BoundaryLog.stitch
#print axioms BoundaryLog.long_zero
#print axioms BoundaryLog.separated
#print axioms BoundaryLog.modes_iff
#print axioms Batch.second83
#print axioms Batch.third83
#print axioms Boxes.head2N9
#print axioms Boxes.head3N9
#print axioms strict_all_of_modes

end VortexM2
