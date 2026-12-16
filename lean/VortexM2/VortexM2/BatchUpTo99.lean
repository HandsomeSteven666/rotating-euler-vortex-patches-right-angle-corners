import VortexM2.BatchUpTo91
import VortexM2.LeafR2N91
import VortexM2.LeafR3N91
import VortexM2.LeafR2N92
import VortexM2.LeafR3N92
import VortexM2.LeafR2N93
import VortexM2.LeafR3N93
import VortexM2.LeafR2N94
import VortexM2.LeafR3N94
import VortexM2.LeafR2N95
import VortexM2.LeafR3N95
import VortexM2.LeafR2N96
import VortexM2.LeafR3N96
import VortexM2.LeafR2N97
import VortexM2.LeafR3N97
import VortexM2.LeafR2N98
import VortexM2.LeafR3N98

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second99 : Prefix Second 99 :=
  (extend (extend (extend (extend (extend (extend (extend (extend second91
    (second Leaf.R2N91.checked (by decide +kernel)))
    (second Leaf.R2N92.checked (by decide +kernel)))
    (second Leaf.R2N93.checked (by decide +kernel)))
    (second Leaf.R2N94.checked (by decide +kernel)))
    (second Leaf.R2N95.checked (by decide +kernel)))
    (second Leaf.R2N96.checked (by decide +kernel)))
    (second Leaf.R2N97.checked (by decide +kernel)))
    (second Leaf.R2N98.checked (by decide +kernel)))

theorem third99 : Prefix Third 99 :=
  (extend (extend (extend (extend (extend (extend (extend (extend third91
    (third Leaf.R3N91.checked (by decide +kernel)))
    (third Leaf.R3N92.checked (by decide +kernel)))
    (third Leaf.R3N93.checked (by decide +kernel)))
    (third Leaf.R3N94.checked (by decide +kernel)))
    (third Leaf.R3N95.checked (by decide +kernel)))
    (third Leaf.R3N96.checked (by decide +kernel)))
    (third Leaf.R3N97.checked (by decide +kernel)))
    (third Leaf.R3N98.checked (by decide +kernel)))

end VortexM2.Batch
