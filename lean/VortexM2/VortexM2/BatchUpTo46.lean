import VortexM2.BatchUpTo26
import VortexM2.LeafR2N26
import VortexM2.LeafR3N26
import VortexM2.LeafR2N27
import VortexM2.LeafR3N27
import VortexM2.LeafR2N28
import VortexM2.LeafR3N28
import VortexM2.LeafR2N29
import VortexM2.LeafR3N29
import VortexM2.LeafR2N30
import VortexM2.LeafR3N30
import VortexM2.LeafR2N31
import VortexM2.LeafR3N31
import VortexM2.LeafR2N32
import VortexM2.LeafR3N32
import VortexM2.LeafR2N33
import VortexM2.LeafR3N33
import VortexM2.LeafR2N34
import VortexM2.LeafR3N34
import VortexM2.LeafR2N35
import VortexM2.LeafR3N35
import VortexM2.LeafR2N36
import VortexM2.LeafR3N36
import VortexM2.LeafR2N37
import VortexM2.LeafR3N37
import VortexM2.LeafR2N38
import VortexM2.LeafR3N38
import VortexM2.LeafR2N39
import VortexM2.LeafR3N39
import VortexM2.LeafR2N40
import VortexM2.LeafR3N40
import VortexM2.LeafR2N41
import VortexM2.LeafR3N41
import VortexM2.LeafR2N42
import VortexM2.LeafR3N42
import VortexM2.LeafR2N43
import VortexM2.LeafR3N43
import VortexM2.LeafR2N44
import VortexM2.LeafR3N44
import VortexM2.LeafR2N45
import VortexM2.LeafR3N45

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second38 : Prefix Second 38 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second26
    (second Leaf.R2N26.checked (by decide +kernel)))
    (second Leaf.R2N27.checked (by decide +kernel)))
    (second Leaf.R2N28.checked (by decide +kernel)))
    (second Leaf.R2N29.checked (by decide +kernel)))
    (second Leaf.R2N30.checked (by decide +kernel)))
    (second Leaf.R2N31.checked (by decide +kernel)))
    (second Leaf.R2N32.checked (by decide +kernel)))
    (second Leaf.R2N33.checked (by decide +kernel)))
    (second Leaf.R2N34.checked (by decide +kernel)))
    (second Leaf.R2N35.checked (by decide +kernel)))
    (second Leaf.R2N36.checked (by decide +kernel)))
    (second Leaf.R2N37.checked (by decide +kernel)))

theorem second46 : Prefix Second 46 :=
  (extend (extend (extend (extend (extend (extend (extend (extend second38
    (second Leaf.R2N38.checked (by decide +kernel)))
    (second Leaf.R2N39.checked (by decide +kernel)))
    (second Leaf.R2N40.checked (by decide +kernel)))
    (second Leaf.R2N41.checked (by decide +kernel)))
    (second Leaf.R2N42.checked (by decide +kernel)))
    (second Leaf.R2N43.checked (by decide +kernel)))
    (second Leaf.R2N44.checked (by decide +kernel)))
    (second Leaf.R2N45.checked (by decide +kernel)))

theorem third38 : Prefix Third 38 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third26
    (third Leaf.R3N26.checked (by decide +kernel)))
    (third Leaf.R3N27.checked (by decide +kernel)))
    (third Leaf.R3N28.checked (by decide +kernel)))
    (third Leaf.R3N29.checked (by decide +kernel)))
    (third Leaf.R3N30.checked (by decide +kernel)))
    (third Leaf.R3N31.checked (by decide +kernel)))
    (third Leaf.R3N32.checked (by decide +kernel)))
    (third Leaf.R3N33.checked (by decide +kernel)))
    (third Leaf.R3N34.checked (by decide +kernel)))
    (third Leaf.R3N35.checked (by decide +kernel)))
    (third Leaf.R3N36.checked (by decide +kernel)))
    (third Leaf.R3N37.checked (by decide +kernel)))

theorem third46 : Prefix Third 46 :=
  (extend (extend (extend (extend (extend (extend (extend (extend third38
    (third Leaf.R3N38.checked (by decide +kernel)))
    (third Leaf.R3N39.checked (by decide +kernel)))
    (third Leaf.R3N40.checked (by decide +kernel)))
    (third Leaf.R3N41.checked (by decide +kernel)))
    (third Leaf.R3N42.checked (by decide +kernel)))
    (third Leaf.R3N43.checked (by decide +kernel)))
    (third Leaf.R3N44.checked (by decide +kernel)))
    (third Leaf.R3N45.checked (by decide +kernel)))

end VortexM2.Batch
