import VortexM2.BatchUpTo128
import VortexM2.LeafR2N128
import VortexM2.LeafR3N128
import VortexM2.LeafR2N129
import VortexM2.LeafR3N129
import VortexM2.LeafR2N130
import VortexM2.LeafR3N130
import VortexM2.LeafR2N131
import VortexM2.LeafR3N131
import VortexM2.LeafR2N132
import VortexM2.LeafR3N132
import VortexM2.LeafR2N133
import VortexM2.LeafR3N133
import VortexM2.LeafR2N134
import VortexM2.LeafR3N134
import VortexM2.LeafR2N135
import VortexM2.LeafR3N135
import VortexM2.LeafR2N136
import VortexM2.LeafR3N136
import VortexM2.LeafR2N137
import VortexM2.LeafR3N137
import VortexM2.LeafR2N138
import VortexM2.LeafR3N138
import VortexM2.LeafR2N139
import VortexM2.LeafR3N139

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second140 : Prefix Second 140 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second128
    (second Leaf.R2N128.checked (by decide +kernel)))
    (second Leaf.R2N129.checked (by decide +kernel)))
    (second Leaf.R2N130.checked (by decide +kernel)))
    (second Leaf.R2N131.checked (by decide +kernel)))
    (second Leaf.R2N132.checked (by decide +kernel)))
    (second Leaf.R2N133.checked (by decide +kernel)))
    (second Leaf.R2N134.checked (by decide +kernel)))
    (second Leaf.R2N135.checked (by decide +kernel)))
    (second Leaf.R2N136.checked (by decide +kernel)))
    (second Leaf.R2N137.checked (by decide +kernel)))
    (second Leaf.R2N138.checked (by decide +kernel)))
    (second Leaf.R2N139.checked (by decide +kernel)))

theorem third140 : Prefix Third 140 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third128
    (third Leaf.R3N128.checked (by decide +kernel)))
    (third Leaf.R3N129.checked (by decide +kernel)))
    (third Leaf.R3N130.checked (by decide +kernel)))
    (third Leaf.R3N131.checked (by decide +kernel)))
    (third Leaf.R3N132.checked (by decide +kernel)))
    (third Leaf.R3N133.checked (by decide +kernel)))
    (third Leaf.R3N134.checked (by decide +kernel)))
    (third Leaf.R3N135.checked (by decide +kernel)))
    (third Leaf.R3N136.checked (by decide +kernel)))
    (third Leaf.R3N137.checked (by decide +kernel)))
    (third Leaf.R3N138.checked (by decide +kernel)))
    (third Leaf.R3N139.checked (by decide +kernel)))

end VortexM2.Batch
