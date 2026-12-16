import VortexM2.Stage82
import VortexM2.LensBudget

namespace VortexM2

theorem strict_all_of_lens
    (hr : Lens.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Lens.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Lens.models_two Boxes.close2N66 hr) hb
    (Lens.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Lens.nearest
#check Lens.extension
#check Lens.loss_fit
#check Lens.nodes
#check Lens.contract
#check Lens.normalized_bound
#check Lens.count_small
#check Lens.grid_cover
#check Lens.node_error
#check Lens.slots_le
#check Lens.workload_total
#check Lens.models_two
#check Lens.models_three
#check strict_all_of_lens
#print axioms strict_ge_four
#print axioms Lens.nearest
#print axioms Lens.extension
#print axioms Lens.loss_fit
#print axioms Lens.nodes
#print axioms Lens.contract
#print axioms Lens.normalized_bound
#print axioms Lens.count_small
#print axioms Lens.grid_cover
#print axioms Lens.node_error
#print axioms Lens.slots_le
#print axioms Lens.workload_total
#print axioms Lens.models_two
#print axioms Lens.models_three
#print axioms strict_all_of_lens

end VortexM2
