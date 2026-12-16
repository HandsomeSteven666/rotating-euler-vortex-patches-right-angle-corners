import VortexM2.Stage83
import VortexM2.RelayModels
import VortexM2.RelayBudget

namespace VortexM2

theorem strict_all_of_relay
    (hr : Relay.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Relay.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Relay.models_two Boxes.close2N66 hr) hb
    (Relay.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Relay.split
#check Relay.Accurate.next
#check Relay.Run.error
#check Relay.built_ok
#check Relay.moment_error
#check Relay.node_error
#check Relay.visits_total
#check Relay.models_two
#check Relay.models_three
#check strict_all_of_relay
#print axioms strict_ge_four
#print axioms Relay.split
#print axioms Relay.Accurate.next
#print axioms Relay.Run.error
#print axioms Relay.built_ok
#print axioms Relay.moment_error
#print axioms Relay.node_error
#print axioms Relay.visits_total
#print axioms Relay.models_two
#print axioms Relay.models_three
#print axioms strict_all_of_relay

end VortexM2
