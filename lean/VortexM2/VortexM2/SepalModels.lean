import VortexM2.SepalPoles

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def source (m : ℕ) := if m = 2 then Hol.source Density.a2 else Hol.source Density.a3

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  remote : Test m (source m)
  fit : Grove.Fit m F α c

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Stem.Models 2 initialNewtonProfile Boxes.u2 c := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact ⟨h.nodes,h.before,poles (M:=5*Real.pi) Atlas.test2 (by rw [he]; exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ h.remote,h.fit⟩

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Stem.Models 3 Solo.F Boxes.u3 c := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact ⟨h.nodes,h.before,poles (M:=2*Real.pi) Atlas.test3 (by rw [he]; exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ h.remote,h.fit⟩

end
end VortexM2.Sepal
