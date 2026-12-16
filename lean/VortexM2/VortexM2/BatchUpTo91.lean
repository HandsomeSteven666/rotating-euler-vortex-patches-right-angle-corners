import VortexM2.BatchUpTo83
import VortexM2.LeafR2N83
import VortexM2.LeafR3N83
import VortexM2.LeafR2N84
import VortexM2.LeafR3N84
import VortexM2.LeafR2N85
import VortexM2.LeafR3N85
import VortexM2.LeafR2N86
import VortexM2.LeafR3N86
import VortexM2.LeafR2N87
import VortexM2.LeafR3N87
import VortexM2.LeafR2N88
import VortexM2.LeafR3N88
import VortexM2.LeafR2N89
import VortexM2.LeafR3N89
import VortexM2.LeafR2N90
import VortexM2.LeafR3N90

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second91 : Prefix Second 91 :=
  (extend (extend (extend (extend (extend (extend (extend (extend second83
    (second Leaf.R2N83.checked (by decide +kernel)))
    (second Leaf.R2N84.checked (by decide +kernel)))
    (second Leaf.R2N85.checked (by decide +kernel)))
    (second Leaf.R2N86.checked (by decide +kernel)))
    (second Leaf.R2N87.checked (by decide +kernel)))
    (second Leaf.R2N88.checked (by decide +kernel)))
    (second Leaf.R2N89.checked (by decide +kernel)))
    (second Leaf.R2N90.checked (by decide +kernel)))

theorem third91 : Prefix Third 91 :=
  (extend (extend (extend (extend (extend (extend (extend (extend third83
    (third Leaf.R3N83.checked (by decide +kernel)))
    (third Leaf.R3N84.checked (by decide +kernel)))
    (third Leaf.R3N85.checked (by decide +kernel)))
    (third Leaf.R3N86.checked (by decide +kernel)))
    (third Leaf.R3N87.checked (by decide +kernel)))
    (third Leaf.R3N88.checked (by decide +kernel)))
    (third Leaf.R3N89.checked (by decide +kernel)))
    (third Leaf.R3N90.checked (by decide +kernel)))

end VortexM2.Batch
