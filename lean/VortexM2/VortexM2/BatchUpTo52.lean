import VortexM2.BatchUpTo46
import VortexM2.LeafR2N46
import VortexM2.LeafR3N46
import VortexM2.LeafR2N47
import VortexM2.LeafR3N47
import VortexM2.LeafR2N48
import VortexM2.LeafR3N48
import VortexM2.LeafR2N49
import VortexM2.LeafR3N49
import VortexM2.LeafR2N50
import VortexM2.LeafR3N50
import VortexM2.LeafR2N51
import VortexM2.LeafR3N51

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second52 : Prefix Second 52 :=
  (extend (extend (extend (extend (extend (extend second46
    (second Leaf.R2N46.checked (by decide +kernel)))
    (second Leaf.R2N47.checked (by decide +kernel)))
    (second Leaf.R2N48.checked (by decide +kernel)))
    (second Leaf.R2N49.checked (by decide +kernel)))
    (second Leaf.R2N50.checked (by decide +kernel)))
    (second Leaf.R2N51.checked (by decide +kernel)))

theorem third52 : Prefix Third 52 :=
  (extend (extend (extend (extend (extend (extend third46
    (third Leaf.R3N46.checked (by decide +kernel)))
    (third Leaf.R3N47.checked (by decide +kernel)))
    (third Leaf.R3N48.checked (by decide +kernel)))
    (third Leaf.R3N49.checked (by decide +kernel)))
    (third Leaf.R3N50.checked (by decide +kernel)))
    (third Leaf.R3N51.checked (by decide +kernel)))

end VortexM2.Batch
