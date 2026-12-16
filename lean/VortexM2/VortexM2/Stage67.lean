import VortexM2.Stage66
import VortexM2.BoundaryLogResidual
import VortexM2.BatchUpTo62
import VortexM2.BoxesTo4

namespace VortexM2

theorem strict_all_of_boundary
    (hr : BoundaryLog.Bands 2 initialNewtonProfile residualCap)
    (hc : Boxes.Rest2N4)
    (hs : ∀ j, 62 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.Bands 3 Solo.F (24/100000000000))
    (hd : Boxes.Rest3N4)
    (hu : ∀ j, 62 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second62
      ⟨(BoundaryLog.bands_iff le_rfl Bridge.frame2 _).mp hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N4 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third62
      ⟨(BoundaryLog.bands_iff (by decide : 2 ≤ 3) Bridge.frame3 _).mp ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N4 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.physical
#check BoundaryLog.avg
#check BoundaryLog.bottom
#check BoundaryLog.residual_eq
#check BoundaryLog.bands_iff
#check Batch.second62
#check Batch.third62
#check Boxes.head2N4
#check Boxes.head3N4
#check strict_all_of_boundary
#print axioms strict_ge_four
#print axioms BoundaryLog.physical
#print axioms BoundaryLog.avg
#print axioms BoundaryLog.bottom
#print axioms BoundaryLog.residual_eq
#print axioms BoundaryLog.bands_iff
#print axioms Batch.second62
#print axioms Batch.third62
#print axioms Boxes.head2N4
#print axioms Boxes.head3N4
#print axioms strict_all_of_boundary

end VortexM2
