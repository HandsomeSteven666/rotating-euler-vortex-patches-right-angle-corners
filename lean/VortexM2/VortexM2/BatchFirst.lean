import VortexM2.BatchProgress
import VortexM2.BatchR2N0
import VortexM2.LeafR2N1
import VortexM2.LeafR2N2
import VortexM2.LeafR3N0
import VortexM2.LeafR3N1
import VortexM2.LeafR3N2

open Set MeasureTheory Filter
namespace VortexM2.Batch
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {c e ds : List ℕ}

set_option maxRecDepth 8000

theorem second3 : Prefix Second 3 :=
  extend (extend (extend (nil Second)
    R2N0.checked)
    (second Leaf.R2N1.checked (by decide +kernel)))
    (second Leaf.R2N2.checked (by decide +kernel))

theorem third3 : Prefix Third 3 :=
  extend (extend (extend (nil Third)
    (third Leaf.R3N0.checked (by decide +kernel)))
    (third Leaf.R3N1.checked (by decide +kernel)))
    (third Leaf.R3N2.checked (by decide +kernel))

end
end VortexM2.Batch
