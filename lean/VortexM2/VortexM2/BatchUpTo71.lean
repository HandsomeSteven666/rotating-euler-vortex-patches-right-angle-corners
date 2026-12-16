import VortexM2.BatchUpTo62
import VortexM2.LeafR2N62
import VortexM2.LeafR3N62
import VortexM2.LeafR2N63
import VortexM2.LeafR3N63
import VortexM2.LeafR2N64
import VortexM2.LeafR3N64
import VortexM2.LeafR2N65
import VortexM2.LeafR3N65
import VortexM2.LeafR2N66
import VortexM2.LeafR3N66
import VortexM2.LeafR2N67
import VortexM2.LeafR3N67
import VortexM2.LeafR2N68
import VortexM2.LeafR3N68
import VortexM2.LeafR2N69
import VortexM2.LeafR3N69
import VortexM2.LeafR2N70
import VortexM2.LeafR3N70

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second71 : Prefix Second 71 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend second62
    (second Leaf.R2N62.checked (by decide +kernel)))
    (second Leaf.R2N63.checked (by decide +kernel)))
    (second Leaf.R2N64.checked (by decide +kernel)))
    (second Leaf.R2N65.checked (by decide +kernel)))
    (second Leaf.R2N66.checked (by decide +kernel)))
    (second Leaf.R2N67.checked (by decide +kernel)))
    (second Leaf.R2N68.checked (by decide +kernel)))
    (second Leaf.R2N69.checked (by decide +kernel)))
    (second Leaf.R2N70.checked (by decide +kernel)))

theorem third71 : Prefix Third 71 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend third62
    (third Leaf.R3N62.checked (by decide +kernel)))
    (third Leaf.R3N63.checked (by decide +kernel)))
    (third Leaf.R3N64.checked (by decide +kernel)))
    (third Leaf.R3N65.checked (by decide +kernel)))
    (third Leaf.R3N66.checked (by decide +kernel)))
    (third Leaf.R3N67.checked (by decide +kernel)))
    (third Leaf.R3N68.checked (by decide +kernel)))
    (third Leaf.R3N69.checked (by decide +kernel)))
    (third Leaf.R3N70.checked (by decide +kernel)))

end VortexM2.Batch
