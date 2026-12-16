import VortexM2.Stage74
import VortexM2.BoundaryLogDiscreteBands
import VortexM2.BatchUpTo128
import VortexM2.BoxesTo24

namespace VortexM2

theorem strict_all_of_discrete
    (hr : BoundaryLog.DiscreteBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N24)
    (hs : ∀ j, 128 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.DiscreteBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N24)
    (hu : ∀ j, 128 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second128
      ⟨BoundaryLog.discrete_two (Boxes.close2N24 hc) hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N24 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third128
      ⟨BoundaryLog.discrete_three (Boxes.close3N24 hd) ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N24 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.fraction_bound
#check BoundaryLog.groupMode_bound
#check BoundaryLog.mode_disc
#check BoundaryLog.paired_error
#check BoundaryLog.sample_moment_error
#check BoundaryLog.CoefBound.change
#check BoundaryLog.change_long
#check BoundaryLog.sampled_long_error
#check BoundaryLog.discrete_error
#check BoundaryLog.discrete_two
#check BoundaryLog.discrete_three
#check Batch.second128
#check Batch.third128
#check Boxes.head2N24
#check Boxes.head3N24
#check strict_all_of_discrete
#print axioms strict_ge_four
#print axioms BoundaryLog.fraction_bound
#print axioms BoundaryLog.groupMode_bound
#print axioms BoundaryLog.mode_disc
#print axioms BoundaryLog.paired_error
#print axioms BoundaryLog.sample_moment_error
#print axioms BoundaryLog.CoefBound.change
#print axioms BoundaryLog.change_long
#print axioms BoundaryLog.sampled_long_error
#print axioms BoundaryLog.discrete_error
#print axioms BoundaryLog.discrete_two
#print axioms BoundaryLog.discrete_three
#print axioms Batch.second128
#print axioms Batch.third128
#print axioms Boxes.head2N24
#print axioms Boxes.head3N24
#print axioms strict_all_of_discrete

end VortexM2
