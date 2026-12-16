import VortexM2.BatchUpTo52
import VortexM2.LeafR2N52
import VortexM2.LeafR3N52
import VortexM2.LeafR2N53
import VortexM2.LeafR3N53
import VortexM2.LeafR2N54
import VortexM2.LeafR3N54
import VortexM2.LeafR2N55
import VortexM2.LeafR3N55
import VortexM2.LeafR2N56
import VortexM2.LeafR3N56
import VortexM2.LeafR2N57
import VortexM2.LeafR3N57
import VortexM2.LeafR2N58
import VortexM2.LeafR3N58
import VortexM2.LeafR2N59
import VortexM2.LeafR3N59
import VortexM2.LeafR2N60
import VortexM2.LeafR3N60
import VortexM2.LeafR3N61

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second62 : Prefix Second 62 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second52
    (second Leaf.R2N52.checked (by decide +kernel)))
    (second Leaf.R2N53.checked (by decide +kernel)))
    (second Leaf.R2N54.checked (by decide +kernel)))
    (second Leaf.R2N55.checked (by decide +kernel)))
    (second Leaf.R2N56.checked (by decide +kernel)))
    (second Leaf.R2N57.checked (by decide +kernel)))
    (second Leaf.R2N58.checked (by decide +kernel)))
    (second Leaf.R2N59.checked (by decide +kernel)))
    (second Leaf.R2N60.checked (by decide +kernel)))
    Polar.doneR2N61)

theorem third62 : Prefix Third 62 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third52
    (third Leaf.R3N52.checked (by decide +kernel)))
    (third Leaf.R3N53.checked (by decide +kernel)))
    (third Leaf.R3N54.checked (by decide +kernel)))
    (third Leaf.R3N55.checked (by decide +kernel)))
    (third Leaf.R3N56.checked (by decide +kernel)))
    (third Leaf.R3N57.checked (by decide +kernel)))
    (third Leaf.R3N58.checked (by decide +kernel)))
    (third Leaf.R3N59.checked (by decide +kernel)))
    (third Leaf.R3N60.checked (by decide +kernel)))
    (third Leaf.R3N61.checked (by decide +kernel)))

end VortexM2.Batch
