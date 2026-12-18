import VortexM2.FrondTransfer

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Set
variable {α : ℤ}

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  remote : Test m F
  fit : Grove.Fit m F α c

theorem previous (hm : m ∈ Icc 2 3) (h : Models m F α c) :
    Mask.Models m F α c := ⟨h.nodes,h.before,transfer hm h.remote,h.fit⟩

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Mask.Models 2 initialNewtonProfile Boxes.u2 c := previous ⟨le_rfl,by decide⟩ h

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Mask.Models 3 Solo.F Boxes.u3 c := previous ⟨by decide,le_rfl⟩ h

theorem size_check : (10*2+10*3 : ℕ) = 50 ∧ (2*10*10:ℕ) = 200 := by decide

end
end VortexM2.Frond
