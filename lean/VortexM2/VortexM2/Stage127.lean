import VortexM2.Stage126
import VortexM2.IlexWindow

namespace VortexM2

theorem strict_all_of_ilex
    (hr : Ilex.Before 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Ilex.Before 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_lime (Ilex.core Aspen.two hr) hb (Ilex.core Aspen.three ht) hz m hm

#check strict_ge_four
#check Ilex.sound
#check Ilex.delta_ok
#check Ilex.finalLog
#check Ilex.matched
#check Ilex.window2
#check Ilex.window3
#check Ilex.track
#check Ilex.core
#check strict_all_of_ilex
#check strict_all_of_lime

#print axioms strict_ge_four
#print axioms Ilex.sound
#print axioms Ilex.delta_ok
#print axioms Ilex.finalLog
#print axioms Ilex.matched
#print axioms Ilex.window2
#print axioms Ilex.window3
#print axioms Ilex.track
#print axioms Ilex.core
#print axioms strict_all_of_ilex
#print axioms strict_all_of_lime

end VortexM2
