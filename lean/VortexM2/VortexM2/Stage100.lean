import VortexM2.Stage99
import VortexM2.SepalModels

namespace VortexM2

theorem strict_all_of_sepal
    (hr : Sepal.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Sepal.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_stem (Sepal.two hr) hb (Sepal.three ht) hz m hm

#check strict_ge_four
#check Sepal.all
#check Sepal.coordinate
#check Sepal.zeta_close
#check Sepal.height_error
#check Sepal.guard
#check Sepal.poles
#check Sepal.two
#check Sepal.three
#check strict_all_of_sepal
#print axioms strict_ge_four
#print axioms Sepal.all
#print axioms Sepal.coordinate
#print axioms Sepal.zeta_close
#print axioms Sepal.height_error
#print axioms Sepal.guard
#print axioms Sepal.poles
#print axioms Sepal.two
#print axioms Sepal.three
#print axioms strict_all_of_sepal

end VortexM2
