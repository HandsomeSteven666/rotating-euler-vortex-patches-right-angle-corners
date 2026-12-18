import VortexM2.Stage98
import VortexM2.StemModels

namespace VortexM2

theorem strict_all_of_stem
    (hr : Stem.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Stem.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_frond (Stem.two hr) hb (Stem.three ht) hz m hm

#check strict_ge_four
#check Stem.angle_valid
#check Stem.frequency_bound
#check Stem.verified
#check Stem.movement
#check Stem.move
#check Stem.start_correct
#check Stem.vector_correct
#check Stem.rotation
#check Stem.combine
#check Stem.two
#check Stem.three
#check strict_all_of_stem
#print axioms strict_ge_four
#print axioms Stem.angle_valid
#print axioms Stem.frequency_bound
#print axioms Stem.verified
#print axioms Stem.movement
#print axioms Stem.move
#print axioms Stem.start_correct
#print axioms Stem.vector_correct
#print axioms Stem.rotation
#print axioms Stem.combine
#print axioms Stem.two
#print axioms Stem.three
#print axioms strict_all_of_stem

end VortexM2
