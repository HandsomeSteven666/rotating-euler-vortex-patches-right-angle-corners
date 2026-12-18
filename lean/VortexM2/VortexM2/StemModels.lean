import VortexM2.StemLinks

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {α : ℤ}

def Poles (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ j < m,
    ‖Frond.unitPole m j F t-Frond.pole (Frond.data m i) j (position i t)‖ ≤ 1/2^70

theorem combine (hm : m ∈ Icc 2 3) (h : Poles m F) : Frond.Test m F :=
  fun i hi t ht j hj => ⟨rotation hm hi hj ht,h i hi t ht j hj⟩

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  remote : Poles m F
  fit : Grove.Fit m F α c

theorem transfer (hm : m ∈ Icc 2 3) (h : Models m F α c) :
    Frond.Models m F α c := ⟨h.nodes,h.before,combine hm h.remote,h.fit⟩

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Frond.Models 2 initialNewtonProfile Boxes.u2 c := transfer ⟨le_rfl,by decide⟩ h

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Frond.Models 3 Solo.F Boxes.u3 c := transfer ⟨by decide,le_rfl⟩ h

end
end VortexM2.Stem
