import VortexM2.Stage91
import VortexM2.CrownModels

namespace VortexM2

theorem strict_all_of_crown
    (hr : Crown.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Crown.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_compressed (Crown.two hr) hb (Crown.three ht) hz m hm

#check strict_ge_four
#check Crown.removed_cost
#check Crown.stencil_bound
#check Crown.last_two
#check Crown.last_three
#check strict_all_of_crown
#print axioms strict_ge_four
#print axioms Crown.removed_cost
#print axioms Crown.stencil_bound
#print axioms Crown.last_two
#print axioms Crown.last_three
#print axioms strict_all_of_crown

end VortexM2
