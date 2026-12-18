import VortexM2.Stage92
import VortexM2.BoughModels

namespace VortexM2

theorem strict_all_of_bough
    (hr : Bough.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Bough.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_crown (Bough.two hr) hb (Bough.three ht) hz m hm

#check strict_ge_four
#check Bough.audit2
#check Bough.audit3
#check Bough.chord_close
#check Bough.chunk_bound
#check Bough.total_bound
#check Bough.total_real
#check Bough.stencil_bound
#check Bough.compare
#check Bough.middle_two
#check Bough.middle_three
#check Bough.two
#check Bough.three
#check strict_all_of_bough
#print axioms strict_ge_four
#print axioms Bough.audit2
#print axioms Bough.audit3
#print axioms Bough.chord_close
#print axioms Bough.chunk_bound
#print axioms Bough.total_bound
#print axioms Bough.total_real
#print axioms Bough.stencil_bound
#print axioms Bough.compare
#print axioms Bough.middle_two
#print axioms Bough.middle_three
#print axioms Bough.two
#print axioms Bough.three
#print axioms strict_all_of_bough

end VortexM2
