import VortexM2.CalyxEarly

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def Late (m : ℕ) (α : ℤ) (c : ℝ) : Prop :=
  ∀ i ∈ Ico 3 10, ∀ k ∈ Icc (Grove.range i).1 (Grove.range i).2, ∀ x ∈ Icc (-1:ℝ) 1,
    Grove.span (place i x) ∈ Icc (knot k) (knot (k+1)) → ∃ j < 10,
    place i x-1 ∈ Icc (knot j) (knot (j+1)) ∧
    |Pollen.total m i j k α x| ≤ Pollen.budget c (place i x)

theorem fit (hm : m ∈ Icc 2 3) (h : Late m (entry m) (rateC m)) :
    Pollen.Fit m (entry m) (rateC m) :=
  ⟨fun _ hi _ hx => early hm hi hx,h⟩

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  late : Late m α c

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 (5/10^13)) :
    Pollen.Models 2 initialNewtonProfile Boxes.u2 (5/10^13) :=
  ⟨h.nodes,h.before,fit ⟨le_rfl,by decide⟩ h.late⟩

theorem three (h : Models 3 Solo.F Boxes.u3 (2/10^9)) :
    Pollen.Models 3 Solo.F Boxes.u3 (2/10^9) :=
  ⟨h.nodes,h.before,fit (m:=3) ⟨by decide,le_rfl⟩ h.late⟩

end
end VortexM2.Calyx
