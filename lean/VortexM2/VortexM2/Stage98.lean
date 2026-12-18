import VortexM2.Stage97
import VortexM2.FrondModels

namespace VortexM2

theorem strict_all_of_frond
    (hr : Frond.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Frond.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_mask (Frond.two hr) hb (Frond.three ht) hz m hm

#check strict_ge_four
#check Frond.Exact.bound
#check Frond.exact_cheb
#check Frond.exact_deriv
#check Frond.panels2
#check Frond.panels3
#check Frond.left_ok
#check Frond.trace_ok
#check Frond.verified
#check Frond.transfer
#check Frond.two
#check Frond.three
#check strict_all_of_frond
#print axioms strict_ge_four
#print axioms Frond.Exact.bound
#print axioms Frond.exact_cheb
#print axioms Frond.exact_deriv
#print axioms Frond.panels2
#print axioms Frond.panels3
#print axioms Frond.left_ok
#print axioms Frond.trace_ok
#print axioms Frond.verified
#print axioms Frond.transfer
#print axioms Frond.two
#print axioms Frond.three
#print axioms strict_all_of_frond

end VortexM2
