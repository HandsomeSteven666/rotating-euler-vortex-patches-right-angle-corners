import VortexM2.Stage146
import VortexM2.AzaleaWindow

namespace VortexM2

theorem strict_all_of_azalea
    (hr : Azalea.Early 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Azalea.Early 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_camellia (Azalea.rest Aspen.two hr) hb (Azalea.rest Aspen.three ht) hz m hm

#check strict_ge_four
#check Azalea.close
#check Azalea.spin_ok
#check Azalea.correction_eq
#check Azalea.adj_error
#check Azalea.compare
#check Azalea.match_bound
#check Azalea.track
#check Azalea.window2
#check Azalea.window3
#check Azalea.core
#check strict_all_of_azalea
#check strict_all_of_lime

#print axioms strict_ge_four
#print axioms Azalea.close
#print axioms Azalea.spin_ok
#print axioms Azalea.correction_eq
#print axioms Azalea.adj_error
#print axioms Azalea.compare
#print axioms Azalea.match_bound
#print axioms Azalea.track
#print axioms Azalea.window2
#print axioms Azalea.window3
#print axioms Azalea.core
#print axioms strict_all_of_azalea
#print axioms strict_all_of_lime

end VortexM2
