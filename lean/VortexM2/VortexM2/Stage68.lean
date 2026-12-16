import VortexM2.Stage67
import VortexM2.BoundaryLogReduction
import VortexM2.BatchUpTo71
import VortexM2.BoxesTo7

namespace VortexM2

theorem strict_all_of_series
    (hr : BoundaryLog.CutBands 2 29 initialNewtonProfile (239/1000000000000000))
    (hc : Boxes.Rest2N7)
    (hs : ∀ j, 71 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.CutBands 3 24 Solo.F (239/1000000000000))
    (hd : Boxes.Rest3N7)
    (hu : ∀ j, 71 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second71
      ⟨BoundaryLog.two hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N7 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third71
      ⟨BoundaryLog.three ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N7 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.harmonic_zero
#check BoundaryLog.correction
#check BoundaryLog.balanced_iff
#check BoundaryLog.separation
#check BoundaryLog.small_shift
#check BoundaryLog.piece_error
#check BoundaryLog.integral_bound
#check BoundaryLog.two
#check BoundaryLog.three
#check Batch.second71
#check Batch.third71
#check Boxes.head2N7
#check Boxes.head3N7
#check strict_all_of_series
#print axioms strict_ge_four
#print axioms BoundaryLog.harmonic_zero
#print axioms BoundaryLog.correction
#print axioms BoundaryLog.balanced_iff
#print axioms BoundaryLog.separation
#print axioms BoundaryLog.small_shift
#print axioms BoundaryLog.piece_error
#print axioms BoundaryLog.integral_bound
#print axioms BoundaryLog.two
#print axioms BoundaryLog.three
#print axioms Batch.second71
#print axioms Batch.third71
#print axioms Boxes.head2N7
#print axioms Boxes.head3N7
#print axioms strict_all_of_series

end VortexM2
