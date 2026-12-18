import VortexM2.Stage103
import VortexM2.CalyxModels

namespace VortexM2

theorem strict_all_of_calyx
    (hr : Calyx.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Calyx.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_pollen (Calyx.two hr) hb (Calyx.three ht) hz m hm

#check strict_ge_four
#check Calyx.scan_eq
#check Calyx.sound
#check Calyx.replace_arg
#check Calyx.log2
#check Calyx.log96
#check Calyx.early
#check Calyx.fit
#check Calyx.two
#check Calyx.three
#check strict_all_of_calyx
#print axioms strict_ge_four
#print axioms Calyx.scan_eq
#print axioms Calyx.sound
#print axioms Calyx.replace_arg
#print axioms Calyx.log2
#print axioms Calyx.log96
#print axioms Calyx.early
#print axioms Calyx.fit
#print axioms Calyx.two
#print axioms Calyx.three
#print axioms strict_all_of_calyx

end VortexM2
