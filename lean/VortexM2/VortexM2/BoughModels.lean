import VortexM2.BoughTransfer
import VortexM2.CrownModels

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Graded (actual place windows Remainder Samples)
open PanelTrace (locate)
open BoundaryLog (Grid)
variable {α : ℤ} {ε δ : ℝ}

theorem middle (ht : Atlas.test A = true) (hu : audit A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (hi : 7 ≤ i) (hj : i < 9) : Remainder (actual m F i) := by
  interval_cases i
  · apply window ht hu hg hm (show Window 20 20 by constructor <;> norm_num)
    intro x
    have he : windows.width 7 = 20 := by norm_num [Grid.width,windows,Graded.edge]
    rw [place,he]
    rfl
  · apply window ht hu hg hm (show Window 40 38 by constructor <;> norm_num)
    intro x
    have he : windows.width 8 = 38 := by norm_num [Grid.width,windows,Graded.edge]
    rw [place,he]
    rfl

theorem middle_two (hi : 7 ≤ i) (hj : i < 9) :
    Remainder (actual 2 initialNewtonProfile i) := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact middle (M:=5*Real.pi) Atlas.test2 audit2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ hi hj

theorem middle_three (hi : 7 ≤ i) (hj : i < 9) :
    Remainder (actual 3 Solo.F i) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact middle (M:=2*Real.pi) Atlas.test3 audit3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ hi hj

def Before (m : ℕ) (F : ℝ → ℝ) := ∀ i < 7, Remainder (actual m F i)

def Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) :=
  Samples m F ∧ Before m F ∧ Crown.Fits m F α ε δ

theorem previous (h : Models m F α ε δ)
    (he : ∀ {i}, 7 ≤ i → i < 9 → Remainder (actual m F i)) :
    Crown.Models m F α ε δ := by
  refine ⟨h.1,fun i hi => ?_,h.2.2⟩
  rcases lt_or_ge i 7 with hh|hh
  · exact h.2.1 i hh
  · exact he hh hi

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 ε δ) :
    Crown.Models 2 initialNewtonProfile Boxes.u2 ε δ := previous h middle_two

theorem three (h : Models 3 Solo.F Boxes.u3 ε δ) :
    Crown.Models 3 Solo.F Boxes.u3 ε δ := previous h middle_three

end
end VortexM2.Bough
