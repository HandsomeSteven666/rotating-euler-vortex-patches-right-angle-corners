import VortexM2.BatchFirst
import VortexM2.LeafR2N3
import VortexM2.LeafR3N3
import VortexM2.LeafR2N4
import VortexM2.LeafR3N4
import VortexM2.LeafR2N5
import VortexM2.LeafR3N5
import VortexM2.LeafR2N6
import VortexM2.LeafR3N6
import VortexM2.LeafR2N7
import VortexM2.LeafR3N7
import VortexM2.LeafR2N8
import VortexM2.LeafR3N8
import VortexM2.LeafR2N9
import VortexM2.LeafR3N9
import VortexM2.LeafR2N10
import VortexM2.LeafR3N10
import VortexM2.LeafR2N11
import VortexM2.LeafR3N11
import VortexM2.LeafR2N12
import VortexM2.LeafR3N12
import VortexM2.LeafR2N13
import VortexM2.LeafR3N13
import VortexM2.LeafR2N14
import VortexM2.LeafR3N14
import VortexM2.LeafR2N15
import VortexM2.LeafR3N15
import VortexM2.LeafR2N16
import VortexM2.LeafR2N17
import VortexM2.LeafR3N17
import VortexM2.LeafR2N18
import VortexM2.LeafR3N18
import VortexM2.LeafR2N19
import VortexM2.LeafR3N19
import VortexM2.LeafR2N20
import VortexM2.LeafR3N20
import VortexM2.LeafR2N21
import VortexM2.LeafR3N21
import VortexM2.LeafR2N22
import VortexM2.LeafR3N22
import VortexM2.LeafR2N23
import VortexM2.LeafR3N23
import VortexM2.LeafR2N24
import VortexM2.LeafR3N24
import VortexM2.LeafR2N25
import VortexM2.LeafR3N25

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second15 : Prefix Second 15 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second3
    (second Leaf.R2N3.checked (by decide +kernel)))
    (second Leaf.R2N4.checked (by decide +kernel)))
    (second Leaf.R2N5.checked (by decide +kernel)))
    (second Leaf.R2N6.checked (by decide +kernel)))
    (second Leaf.R2N7.checked (by decide +kernel)))
    (second Leaf.R2N8.checked (by decide +kernel)))
    (second Leaf.R2N9.checked (by decide +kernel)))
    (second Leaf.R2N10.checked (by decide +kernel)))
    (second Leaf.R2N11.checked (by decide +kernel)))
    (second Leaf.R2N12.checked (by decide +kernel)))
    (second Leaf.R2N13.checked (by decide +kernel)))
    (second Leaf.R2N14.checked (by decide +kernel)))

theorem second26 : Prefix Second 26 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second15
    (second Leaf.R2N15.checked (by decide +kernel)))
    (second Leaf.R2N16.checked (by decide +kernel)))
    (second Leaf.R2N17.checked (by decide +kernel)))
    (second Leaf.R2N18.checked (by decide +kernel)))
    (second Leaf.R2N19.checked (by decide +kernel)))
    (second Leaf.R2N20.checked (by decide +kernel)))
    (second Leaf.R2N21.checked (by decide +kernel)))
    (second Leaf.R2N22.checked (by decide +kernel)))
    (second Leaf.R2N23.checked (by decide +kernel)))
    (second Leaf.R2N24.checked (by decide +kernel)))
    (second Leaf.R2N25.checked (by decide +kernel)))

theorem third15 : Prefix Third 15 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third3
    (third Leaf.R3N3.checked (by decide +kernel)))
    (third Leaf.R3N4.checked (by decide +kernel)))
    (third Leaf.R3N5.checked (by decide +kernel)))
    (third Leaf.R3N6.checked (by decide +kernel)))
    (third Leaf.R3N7.checked (by decide +kernel)))
    (third Leaf.R3N8.checked (by decide +kernel)))
    (third Leaf.R3N9.checked (by decide +kernel)))
    (third Leaf.R3N10.checked (by decide +kernel)))
    (third Leaf.R3N11.checked (by decide +kernel)))
    (third Leaf.R3N12.checked (by decide +kernel)))
    (third Leaf.R3N13.checked (by decide +kernel)))
    (third Leaf.R3N14.checked (by decide +kernel)))

theorem third26 : Prefix Third 26 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third15
    (third Leaf.R3N15.checked (by decide +kernel)))
    Straight.doneR3N16)
    (third Leaf.R3N17.checked (by decide +kernel)))
    (third Leaf.R3N18.checked (by decide +kernel)))
    (third Leaf.R3N19.checked (by decide +kernel)))
    (third Leaf.R3N20.checked (by decide +kernel)))
    (third Leaf.R3N21.checked (by decide +kernel)))
    (third Leaf.R3N22.checked (by decide +kernel)))
    (third Leaf.R3N23.checked (by decide +kernel)))
    (third Leaf.R3N24.checked (by decide +kernel)))
    (third Leaf.R3N25.checked (by decide +kernel)))

end VortexM2.Batch
