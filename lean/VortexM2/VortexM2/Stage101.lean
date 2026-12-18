import VortexM2.Stage100
import VortexM2.BudModels

namespace VortexM2

theorem strict_all_of_bud
    (hr : Bud.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Bud.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_sepal (Bud.two hr) hb (Bud.three ht) hz m hm

#check strict_ge_four
#check Bud.identities
#check Bud.tested
#check Bud.height
#check Bud.joint
#check Bud.transfer
#check Bud.two
#check Bud.three
#check strict_all_of_bud
#print axioms strict_ge_four
#print axioms Bud.identities
#print axioms Bud.tested
#print axioms Bud.height
#print axioms Bud.joint
#print axioms Bud.transfer
#print axioms Bud.two
#print axioms Bud.three
#print axioms strict_all_of_bud

end VortexM2
