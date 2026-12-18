import VortexM2.Stage132
import VortexM2.RedwoodWindow

namespace VortexM2

theorem strict_all_of_redwood
    (hr : Elm.Early 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Elm.Early 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_lime (Redwood.core Aspen.two hr) hb (Redwood.core Aspen.three ht) hz m hm

#check strict_ge_four
#check Cypress.sound
#check Cypress.delta_ok
#check Cypress.finalLog
#check Redwood.linear
#check Redwood.compare
#check Redwood.match_bound
#check Redwood.track
#check Redwood.window2
#check Redwood.window3
#check Redwood.covered
#check Redwood.core
#check strict_all_of_redwood
#check strict_all_of_lime

#print axioms strict_ge_four
#print axioms Cypress.sound
#print axioms Cypress.delta_ok
#print axioms Cypress.finalLog
#print axioms Redwood.linear
#print axioms Redwood.compare
#print axioms Redwood.match_bound
#print axioms Redwood.track
#print axioms Redwood.window2
#print axioms Redwood.window3
#print axioms Redwood.covered
#print axioms Redwood.core
#print axioms strict_all_of_redwood
#print axioms strict_all_of_lime

end VortexM2
