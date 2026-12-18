import VortexM2.SapBank

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open PanelTrace RootGrid
open Graded (Samples windows place level)
open VortexM2.Lens (schedule)
variable {α : ℤ} {ε δ : ℝ}

def Fixed (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  Samples m F ∧ Bough.Before m F ∧ Test m F ∧
    ∀ i < schedule.count, ∃ p : List ℤ, p.length ≤ VortexM2.Lens.count m i ∧
      (Density.mass p:ℝ) ≤ ε*10^19 ∧
      ∀ j < VortexM2.Lens.count m i, ∃ k < windows.count, ∃ x ∈ Icc (-1:ℝ) 1,
        place k x = level m i j ∧
        |lookup (bank m) m F α (level m i j) k x -
          PanelTrace.polynomial 0 p (RootGrid.node (VortexM2.Lens.count m i) j)| ≤ δ-2*noise

theorem use_fixed (h : Fixed m F α ε δ) : Models m F α ε δ :=
  ⟨h.1,h.2.1,bank m,h.2.2.1.checked,h.2.2.2⟩

theorem budget : 2*26*(Relay.early.count + Relay.late.count) = 1626768 ∧
    2*19*10 = (380:ℕ) := by decide +kernel

end
end VortexM2.Sap
