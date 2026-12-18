import VortexM2.PollenFit

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  fit : Fit m α c

theorem rate2 : |target 2 Boxes.u2| ≤ 8 := by rw [abs_le]; norm_num [target,Tail.rate,Boxes.u2]
theorem rate3 : |target 3 Boxes.u3| ≤ 8 := by rw [abs_le]; norm_num [target,Tail.rate,Boxes.u3]

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Petal.Models 2 initialNewtonProfile Boxes.u2 c :=
  ⟨h.nodes,h.before,h.fit.transfer profile2 rate2⟩

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Petal.Models 3 Solo.F Boxes.u3 c :=
  ⟨h.nodes,h.before,h.fit.transfer profile3 rate3⟩

end
end VortexM2.Pollen
