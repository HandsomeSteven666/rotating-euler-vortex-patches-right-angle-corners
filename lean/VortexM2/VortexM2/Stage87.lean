import VortexM2.Stage86
import VortexM2.TangentModels
import VortexM2.TangentNodes

namespace VortexM2

theorem strict_all_of_tangent
    (hr : Tangent.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Tangent.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Tangent.models_two Boxes.close2N66 hr) hb
    (Tangent.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Tangent.branch
#check Tangent.plane_eq
#check Tangent.total_error
#check Tangent.error
#check Tangent.scaled_nodes
#check Tangent.reduced
#check Tangent.node_error
#check Tangent.models_two
#check Tangent.models_three
#check strict_all_of_tangent
#print axioms strict_ge_four
#print axioms Tangent.branch
#print axioms Tangent.plane_eq
#print axioms Tangent.total_error
#print axioms Tangent.error
#print axioms Tangent.scaled_nodes
#print axioms Tangent.reduced
#print axioms Tangent.node_error
#print axioms Tangent.models_two
#print axioms Tangent.models_three
#print axioms strict_all_of_tangent

end VortexM2
