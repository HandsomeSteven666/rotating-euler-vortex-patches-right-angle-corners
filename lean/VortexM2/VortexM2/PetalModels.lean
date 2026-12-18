import VortexM2.PetalPoles

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem remote (ha : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hp : Hol.source A = Sepal.source m) : Grove.Test m F :=
  Mask.transfer ha hg hm <| Frond.transfer hm <| Stem.combine hm <|
    Sepal.poles ha hg hm (by rw [hp]; exact all hm)

theorem remote2 : Grove.Test 2 initialNewtonProfile := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact remote (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ rfl

theorem remote3 : Grove.Test 3 Solo.F := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact remote (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ rfl

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  fit : Grove.Fit m F α c

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Bud.Models 2 initialNewtonProfile Boxes.u2 c :=
  ⟨h.nodes,h.before,poles ⟨le_rfl,by decide⟩,h.fit⟩

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Bud.Models 3 Solo.F Boxes.u3 c :=
  ⟨h.nodes,h.before,poles ⟨by decide,le_rfl⟩,h.fit⟩

end
end VortexM2.Petal
