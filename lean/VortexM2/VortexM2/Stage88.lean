import VortexM2.Stage87
import VortexM2.CanopyModels
import VortexM2.CanopyBudget

namespace VortexM2

theorem strict_all_of_canopy
    (hr : Canopy.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Canopy.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Canopy.models_two Boxes.close2N66 hr) hb
    (Canopy.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Canopy.point_error
#check Canopy.exchange
#check Canopy.table_error
#check Canopy.canonical_checked
#check Canopy.table_round
#check Canopy.short_error
#check Canopy.lookup_nodes
#check Canopy.workload_total
#check Canopy.node_error
#check Canopy.models_two
#check Canopy.models_three
#check strict_all_of_canopy
#print axioms strict_ge_four
#print axioms Canopy.point_error
#print axioms Canopy.exchange
#print axioms Canopy.table_error
#print axioms Canopy.canonical_checked
#print axioms Canopy.table_round
#print axioms Canopy.short_error
#print axioms Canopy.lookup_nodes
#print axioms Canopy.workload_total
#print axioms Canopy.node_error
#print axioms Canopy.models_two
#print axioms Canopy.models_three
#print axioms strict_all_of_canopy

end VortexM2
