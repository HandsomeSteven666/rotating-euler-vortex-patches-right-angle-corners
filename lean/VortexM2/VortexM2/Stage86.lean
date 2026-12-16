import VortexM2.Stage85
import VortexM2.WingModels
import VortexM2.WingNodes

namespace VortexM2

theorem strict_all_of_wing
    (hr : Wing.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : Wing.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (Wing.models_two Boxes.close2N66 hr) hb
    (Wing.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Wing.gap
#check Wing.omission
#check Wing.fast_error
#check Wing.replace_nodes
#check Wing.principal_nodes
#check Wing.reduced
#check Wing.node_error
#check Wing.models_two
#check Wing.models_three
#check strict_all_of_wing
#print axioms strict_ge_four
#print axioms Wing.gap
#print axioms Wing.omission
#print axioms Wing.fast_error
#print axioms Wing.replace_nodes
#print axioms Wing.principal_nodes
#print axioms Wing.reduced
#print axioms Wing.node_error
#print axioms Wing.models_two
#print axioms Wing.models_three
#print axioms strict_all_of_wing

end VortexM2
