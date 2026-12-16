import VortexM2.Stage63
import VortexM2.ScaleExpFixed

namespace VortexM2

theorem strict_all_of_integer_moments
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap)
    (hc : ScaleExp.test2 = true)
    (hs : ∀ j, 26 ≤ j → j < 176 → j ≠ 61 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Primitive.Bands 3 Solo.F (24/100000000000))
    (hd : ScaleExp.test3 = true)
    (hu : ∀ j, 26 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_prefix26 ⟨hr,ScaleExp.fixed_two hc,hs⟩ hb
    ⟨ht,ScaleExp.fixed_three hd,fun j hj hl _ => hu j hj hl⟩ hz m hm

#check strict_ge_four
#check ScaleExp.accuracy
#check ScaleExp.area_two
#check ScaleExp.edge_two
#check ScaleExp.area_three
#check ScaleExp.edge_three
#check ScaleExp.fixed_two
#check ScaleExp.fixed_three
#check strict_all_of_integer_moments
#print axioms strict_ge_four
#print axioms ScaleExp.accuracy
#print axioms ScaleExp.area_two
#print axioms ScaleExp.edge_two
#print axioms ScaleExp.area_three
#print axioms ScaleExp.edge_three
#print axioms ScaleExp.fixed_two
#print axioms ScaleExp.fixed_three
#print axioms strict_all_of_integer_moments

end VortexM2
