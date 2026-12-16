import VortexM2.BatchUpTo71
import VortexM2.LeafR2N71
import VortexM2.LeafR3N71
import VortexM2.LeafR2N72
import VortexM2.LeafR3N72
import VortexM2.LeafR2N73
import VortexM2.LeafR3N73
import VortexM2.LeafR2N74
import VortexM2.LeafR3N74

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second75 : Prefix Second 75 :=
  (extend (extend (extend (extend second71
    (second Leaf.R2N71.checked (by decide +kernel)))
    (second Leaf.R2N72.checked (by decide +kernel)))
    (second Leaf.R2N73.checked (by decide +kernel)))
    (second Leaf.R2N74.checked (by decide +kernel)))

theorem third75 : Prefix Third 75 :=
  (extend (extend (extend (extend third71
    (third Leaf.R3N71.checked (by decide +kernel)))
    (third Leaf.R3N72.checked (by decide +kernel)))
    (third Leaf.R3N73.checked (by decide +kernel)))
    (third Leaf.R3N74.checked (by decide +kernel)))

end VortexM2.Batch
