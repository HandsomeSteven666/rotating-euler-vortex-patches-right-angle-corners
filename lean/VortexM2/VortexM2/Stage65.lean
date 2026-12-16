import VortexM2.Stage64
import VortexM2.BatchUpTo46
import VortexM2.BoxR2G0I0N1
import VortexM2.BoxR3G0I0N1

namespace VortexM2

theorem strict_all_of_boxes
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap)
    (hc : Boxes.Second)
    (hs : ∀ j, 46 ≤ j → j < 176 → j ≠ 61 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Primitive.Bands 3 Solo.F (24/100000000000))
    (hd : Boxes.Third)
    (hu : ∀ j, 46 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second46 ⟨hr, ScaleExp.fixed_two (Boxes.test2 hc), hs⟩) hb
    (Batch.rest3 Batch.third46 ⟨ht, ScaleExp.fixed_three (Boxes.test3 hd), fun j hj hl _ =>
      hu j hj hl⟩) hz m hm

#check strict_ge_four
#check Batch.second46
#check Batch.third46
#check Boxes.guard2
#check Boxes.guard3
#check Boxes.P2G0I0.result
#check Boxes.P3G0I0.result
#check strict_all_of_boxes
#print axioms strict_ge_four
#print axioms Batch.second46
#print axioms Batch.third46
#print axioms Boxes.guard2
#print axioms Boxes.guard3
#print axioms Boxes.P2G0I0.result
#print axioms Boxes.P3G0I0.result
#print axioms strict_all_of_boxes

end VortexM2
