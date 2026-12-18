import VortexM2.Stage138
import VortexM2.CamelliaWindow

namespace VortexM2

theorem strict_all_of_camellia
    (hr : Camellia.Early 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Camellia.Early 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_redwood (Camellia.rest Aspen.two hr) hb (Camellia.rest Aspen.three ht) hz m hm

#check strict_ge_four
#check Camellia.rotate
#check Camellia.adj_error
#check Camellia.compare
#check Camellia.result
#check Camellia.match_bound
#check Camellia.track
#check Camellia.window2
#check Camellia.window3
#check Camellia.core
#check strict_all_of_camellia
#check strict_all_of_lime

#print axioms strict_ge_four
#print axioms Camellia.rotate
#print axioms Camellia.adj_error
#print axioms Camellia.compare
#print axioms Camellia.result
#print axioms Camellia.match_bound
#print axioms Camellia.track
#print axioms Camellia.window2
#print axioms Camellia.window3
#print axioms Camellia.core
#print axioms strict_all_of_camellia
#print axioms strict_all_of_lime

end VortexM2
