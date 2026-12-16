import VortexM2.BatchUpTo121
import VortexM2.LeafR2N121
import VortexM2.LeafR3N121
import VortexM2.LeafR2N122
import VortexM2.LeafR3N122
import VortexM2.LeafR2N123
import VortexM2.LeafR3N123
import VortexM2.LeafR2N124
import VortexM2.LeafR3N124
import VortexM2.LeafR2N125
import VortexM2.LeafR3N125
import VortexM2.LeafR2N126
import VortexM2.LeafR3N126
import VortexM2.LeafR2N127
import VortexM2.LeafR3N127

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second128 : Prefix Second 128 :=
  (extend (extend (extend (extend (extend (extend (extend second121
    (second Leaf.R2N121.checked (by decide +kernel)))
    (second Leaf.R2N122.checked (by decide +kernel)))
    (second Leaf.R2N123.checked (by decide +kernel)))
    (second Leaf.R2N124.checked (by decide +kernel)))
    (second Leaf.R2N125.checked (by decide +kernel)))
    (second Leaf.R2N126.checked (by decide +kernel)))
    (second Leaf.R2N127.checked (by decide +kernel)))

theorem third128 : Prefix Third 128 :=
  (extend (extend (extend (extend (extend (extend (extend third121
    (third Leaf.R3N121.checked (by decide +kernel)))
    (third Leaf.R3N122.checked (by decide +kernel)))
    (third Leaf.R3N123.checked (by decide +kernel)))
    (third Leaf.R3N124.checked (by decide +kernel)))
    (third Leaf.R3N125.checked (by decide +kernel)))
    (third Leaf.R3N126.checked (by decide +kernel)))
    (third Leaf.R3N127.checked (by decide +kernel)))

end VortexM2.Batch
