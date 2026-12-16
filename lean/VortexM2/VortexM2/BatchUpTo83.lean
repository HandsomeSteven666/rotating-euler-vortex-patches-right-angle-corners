import VortexM2.BatchUpTo75
import VortexM2.LeafR2N75
import VortexM2.LeafR3N75
import VortexM2.LeafR2N76
import VortexM2.LeafR3N76
import VortexM2.LeafR2N77
import VortexM2.LeafR3N77
import VortexM2.LeafR2N78
import VortexM2.LeafR3N78
import VortexM2.LeafR2N79
import VortexM2.LeafR3N79
import VortexM2.LeafR2N80
import VortexM2.LeafR3N80
import VortexM2.LeafR2N81
import VortexM2.LeafR3N81
import VortexM2.LeafR2N82
import VortexM2.LeafR3N82

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second83 : Prefix Second 83 :=
  (extend (extend (extend (extend (extend (extend (extend (extend second75
    (second Leaf.R2N75.checked (by decide +kernel)))
    (second Leaf.R2N76.checked (by decide +kernel)))
    (second Leaf.R2N77.checked (by decide +kernel)))
    (second Leaf.R2N78.checked (by decide +kernel)))
    (second Leaf.R2N79.checked (by decide +kernel)))
    (second Leaf.R2N80.checked (by decide +kernel)))
    (second Leaf.R2N81.checked (by decide +kernel)))
    (second Leaf.R2N82.checked (by decide +kernel)))

theorem third83 : Prefix Third 83 :=
  (extend (extend (extend (extend (extend (extend (extend (extend third75
    (third Leaf.R3N75.checked (by decide +kernel)))
    (third Leaf.R3N76.checked (by decide +kernel)))
    (third Leaf.R3N77.checked (by decide +kernel)))
    (third Leaf.R3N78.checked (by decide +kernel)))
    (third Leaf.R3N79.checked (by decide +kernel)))
    (third Leaf.R3N80.checked (by decide +kernel)))
    (third Leaf.R3N81.checked (by decide +kernel)))
    (third Leaf.R3N82.checked (by decide +kernel)))

end VortexM2.Batch
