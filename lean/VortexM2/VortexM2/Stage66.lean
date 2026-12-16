import VortexM2.Stage65
import VortexM2.BatchUpTo52
import VortexM2.BoxesTo2

namespace VortexM2

theorem strict_all_of_parts
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap)
    (hc : Boxes.Rest2N2)
    (hs : ∀ j, 52 ≤ j → j < 176 → j ≠ 61 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Primitive.Bands 3 Solo.F (24/100000000000))
    (hd : Boxes.Rest3N2)
    (hu : ∀ j, 52 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second52
      ⟨hr, ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N2 hc)), hs⟩) hb
    (Batch.rest3 Batch.third52
      ⟨ht, ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N2 hd)), fun j hj hl _ =>
        hu j hj hl⟩) hz m hm

#check strict_ge_four
#check Boxes.sum_eq
#check Boxes.costs_eq
#check Boxes.done
#check Boxes.head2N2
#check Boxes.head3N2
#check Batch.second52
#check Batch.third52
#check strict_all_of_parts
#print axioms strict_ge_four
#print axioms Boxes.sum_eq
#print axioms Boxes.costs_eq
#print axioms Boxes.done
#print axioms Boxes.head2N2
#print axioms Boxes.head3N2
#print axioms Batch.second52
#print axioms Batch.third52
#print axioms strict_all_of_parts

end VortexM2
