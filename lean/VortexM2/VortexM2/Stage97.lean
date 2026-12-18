import VortexM2.Stage96
import VortexM2.MaskModels

namespace VortexM2

theorem strict_all_of_mask
    (hr : Mask.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Mask.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_grove (Mask.two hr) hb (Mask.three ht) hz m hm

#check strict_ge_four
#check Mask.Check.pop
#check Mask.digit_limit
#check Mask.sound
#check Mask.value
#check Mask.pack_prod
#check Mask.verified
#check Mask.absolute
#check Mask.relative
#check Mask.near
#check Mask.change
#check Mask.transfer
#check Mask.two
#check Mask.three
#check strict_all_of_mask
#print axioms strict_ge_four
#print axioms Mask.Check.pop
#print axioms Mask.digit_limit
#print axioms Mask.sound
#print axioms Mask.value
#print axioms Mask.pack_prod
#print axioms Mask.verified
#print axioms Mask.absolute
#print axioms Mask.relative
#print axioms Mask.near
#print axioms Mask.change
#print axioms Mask.transfer
#print axioms Mask.two
#print axioms Mask.three
#print axioms strict_all_of_mask

end VortexM2
