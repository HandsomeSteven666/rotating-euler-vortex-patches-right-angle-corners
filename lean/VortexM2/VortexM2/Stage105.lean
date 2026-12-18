import VortexM2.Stage104
import VortexM2.OrchidModels

namespace VortexM2

theorem strict_all_of_orchid
    (hr : Orchid.Models 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Orchid.Models 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_calyx (Orchid.two hr) hb (Orchid.three ht) hz m hm

#check strict_ge_four
#check Petal.remote2
#check Petal.remote3
#check Orchid.result_ok
#check Orchid.bound
#check Orchid.conclude
#check Orchid.late
#check Orchid.fit2
#check Orchid.fit3
#check Orchid.two
#check Orchid.three
#check strict_all_of_orchid
#print axioms strict_ge_four
#print axioms Petal.remote2
#print axioms Petal.remote3
#print axioms Orchid.result_ok
#print axioms Orchid.bound
#print axioms Orchid.conclude
#print axioms Orchid.late
#print axioms Orchid.fit2
#print axioms Orchid.fit3
#print axioms Orchid.two
#print axioms Orchid.three
#print axioms strict_all_of_orchid

end VortexM2
