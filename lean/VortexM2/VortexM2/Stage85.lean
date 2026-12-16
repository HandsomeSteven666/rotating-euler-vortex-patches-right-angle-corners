import VortexM2.Stage84
import VortexM2.ReachModels
import VortexM2.ReachBudget

namespace VortexM2

theorem strict_all_of_reach
    (hr : Reach.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Reach.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Reach.models_two Boxes.close2N66 hr) hb
    (Reach.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Reach.Tube.shift
#check Reach.analyticDensity_bound
#check Reach.grid_cover
#check Reach.grid_size
#check Reach.workload_total
#check Reach.node_error
#check Reach.models_two
#check Reach.models_three
#check strict_all_of_reach
#print axioms strict_ge_four
#print axioms Reach.Tube.shift
#print axioms Reach.analyticDensity_bound
#print axioms Reach.grid_cover
#print axioms Reach.grid_size
#print axioms Reach.workload_total
#print axioms Reach.node_error
#print axioms Reach.models_two
#print axioms Reach.models_three
#print axioms strict_all_of_reach

end VortexM2
