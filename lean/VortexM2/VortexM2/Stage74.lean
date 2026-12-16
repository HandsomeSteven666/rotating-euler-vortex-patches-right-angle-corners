import VortexM2.Stage73
import VortexM2.BoundaryLogSamples
import VortexM2.BatchUpTo121
import VortexM2.BoxesTo21

namespace VortexM2

theorem strict_all_of_samples
    (hr : BoundaryLog.SampleBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N21)
    (hs : ∀ j, 121 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.SampleBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N21)
    (hu : ∀ j, 121 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second121
      ⟨BoundaryLog.compact_two (Boxes.close2N21 hc) (BoundaryLog.of_grid ⟨le_rfl,by decide⟩ Bridge.frame2 (BoundaryLog.width_two (BoundaryLog.of_samples hr))),
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N21 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third121
      ⟨BoundaryLog.compact_three (Boxes.close3N21 hd) (BoundaryLog.of_grid ⟨by decide,le_rfl⟩ Bridge.frame3 (BoundaryLog.width_three (BoundaryLog.of_samples ht))),
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N21 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.rate_fits
#check BoundaryLog.ramp_step
#check BoundaryLog.reflect_width
#check BoundaryLog.adaptive_fits
#check BoundaryLog.adaptive_count
#check BoundaryLog.adaptive_accuracy
#check BoundaryLog.of_samples
#check Batch.second121
#check Batch.third121
#check Boxes.head2N21
#check Boxes.head3N21
#check strict_all_of_samples
#print axioms strict_ge_four
#print axioms BoundaryLog.rate_fits
#print axioms BoundaryLog.ramp_step
#print axioms BoundaryLog.reflect_width
#print axioms BoundaryLog.adaptive_fits
#print axioms BoundaryLog.adaptive_count
#print axioms BoundaryLog.adaptive_accuracy
#print axioms BoundaryLog.of_samples
#print axioms Batch.second121
#print axioms Batch.third121
#print axioms Boxes.head2N21
#print axioms Boxes.head3N21
#print axioms strict_all_of_samples

end VortexM2
