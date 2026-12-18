import VortexM2.Stage110
import VortexM2.LimeCertify

namespace VortexM2

theorem strict_all_of_lime
    (hr : Lime.Core 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Lime.Core 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_clover (Lime.direct Aspen.two hr) hb (Lime.direct Aspen.three ht) hz m hm

#check strict_ge_four
#check Lime.cone
#check Lime.distances
#check Lime.rate
#check Lime.ray_bound
#check Lime.prefix2
#check Lime.prefix3
#check Lime.segment
#check Lime.finish
#check Lime.direct
#check strict_all_of_lime
#print axioms strict_ge_four
#print axioms Lime.cone
#print axioms Lime.distances
#print axioms Lime.rate
#print axioms Lime.ray_bound
#print axioms Lime.prefix2
#print axioms Lime.prefix3
#print axioms Lime.segment
#print axioms Lime.finish
#print axioms Lime.direct
#print axioms strict_all_of_lime

end VortexM2
