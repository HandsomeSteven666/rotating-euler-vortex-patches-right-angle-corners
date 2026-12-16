import VortexM2.BatchUpTo140
import VortexM2.LeafR2N140
import VortexM2.LeafR3N140
import VortexM2.LeafR2N141
import VortexM2.LeafR3N141
import VortexM2.LeafR2N142
import VortexM2.LeafR3N142
import VortexM2.LeafR2N143
import VortexM2.LeafR3N143
import VortexM2.LeafR2N144
import VortexM2.LeafR3N144
import VortexM2.LeafR2N145
import VortexM2.LeafR3N145
import VortexM2.LeafR2N146
import VortexM2.LeafR3N146
import VortexM2.LeafR2N147
import VortexM2.LeafR3N147
import VortexM2.LeafR2N148
import VortexM2.LeafR3N148
import VortexM2.LeafR2N149
import VortexM2.LeafR3N149
import VortexM2.LeafR2N150
import VortexM2.LeafR3N150
import VortexM2.LeafR2N151
import VortexM2.LeafR3N151
import VortexM2.LeafR2N152
import VortexM2.LeafR3N152
import VortexM2.LeafR2N153
import VortexM2.LeafR3N153
import VortexM2.LeafR2N154
import VortexM2.LeafR3N154
import VortexM2.LeafR2N155
import VortexM2.LeafR3N155

namespace VortexM2.Batch

set_option maxRecDepth 12000

theorem second152 : Prefix Second 152 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend second140
    (second Leaf.R2N140.checked (by decide +kernel)))
    (second Leaf.R2N141.checked (by decide +kernel)))
    (second Leaf.R2N142.checked (by decide +kernel)))
    (second Leaf.R2N143.checked (by decide +kernel)))
    (second Leaf.R2N144.checked (by decide +kernel)))
    (second Leaf.R2N145.checked (by decide +kernel)))
    (second Leaf.R2N146.checked (by decide +kernel)))
    (second Leaf.R2N147.checked (by decide +kernel)))
    (second Leaf.R2N148.checked (by decide +kernel)))
    (second Leaf.R2N149.checked (by decide +kernel)))
    (second Leaf.R2N150.checked (by decide +kernel)))
    (second Leaf.R2N151.checked (by decide +kernel)))

theorem second156 : Prefix Second 156 :=
  (extend (extend (extend (extend second152
    (second Leaf.R2N152.checked (by decide +kernel)))
    (second Leaf.R2N153.checked (by decide +kernel)))
    (second Leaf.R2N154.checked (by decide +kernel)))
    (second Leaf.R2N155.checked (by decide +kernel)))

theorem third152 : Prefix Third 152 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend third140
    (third Leaf.R3N140.checked (by decide +kernel)))
    (third Leaf.R3N141.checked (by decide +kernel)))
    (third Leaf.R3N142.checked (by decide +kernel)))
    (third Leaf.R3N143.checked (by decide +kernel)))
    (third Leaf.R3N144.checked (by decide +kernel)))
    (third Leaf.R3N145.checked (by decide +kernel)))
    (third Leaf.R3N146.checked (by decide +kernel)))
    (third Leaf.R3N147.checked (by decide +kernel)))
    (third Leaf.R3N148.checked (by decide +kernel)))
    (third Leaf.R3N149.checked (by decide +kernel)))
    (third Leaf.R3N150.checked (by decide +kernel)))
    (third Leaf.R3N151.checked (by decide +kernel)))

theorem third156 : Prefix Third 156 :=
  (extend (extend (extend (extend third152
    (third Leaf.R3N152.checked (by decide +kernel)))
    (third Leaf.R3N153.checked (by decide +kernel)))
    (third Leaf.R3N154.checked (by decide +kernel)))
    (third Leaf.R3N155.checked (by decide +kernel)))

end VortexM2.Batch
