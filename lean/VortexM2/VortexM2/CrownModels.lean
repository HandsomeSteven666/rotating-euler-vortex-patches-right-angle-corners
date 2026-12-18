import VortexM2.CrownLast
import VortexM2.GradedCompressed

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

open PanelTrace RootGrid
open Graded (Samples lookup windows place)
open Relay (Cache)
open VortexM2.Lens (schedule)
variable {α : ℤ} {ε δ : ℝ}

def Fits (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  ∃ C : Cache, Relay.Checked m F C ∧
    ∀ i < schedule.count, ∃ p : List ℤ, p.length ≤ VortexM2.Lens.count m i ∧
      (Density.mass p:ℝ) ≤ ε*10^19 ∧
      ∀ j < VortexM2.Lens.count m i, ∃ k < windows.count, ∃ x ∈ Icc (-1:ℝ) 1,
        place k x = Graded.level m i j ∧
        |lookup C m F α (Graded.level m i j) k x -
          PanelTrace.polynomial 0 p (RootGrid.node (VortexM2.Lens.count m i) j)| ≤ δ-2*noise

def Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) :=
  Samples m F ∧ Before m F ∧ Fits m F α ε δ

theorem to_compressed (h : Models m F α ε δ) (ht : Graded.Remainder (Graded.actual m F 9)) :
    Graded.Compressed m F α ε δ := ⟨h.1,smooth h.2.1 ht,h.2.2⟩

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 ε δ) :
    Graded.Compressed 2 initialNewtonProfile Boxes.u2 ε δ := to_compressed h last_two

theorem three (h : Models 3 Solo.F Boxes.u3 ε δ) :
    Graded.Compressed 3 Solo.F Boxes.u3 ε δ := to_compressed h last_three

end
end VortexM2.Crown
