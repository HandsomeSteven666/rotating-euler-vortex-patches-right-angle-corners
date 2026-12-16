import VortexM2.BoundaryLogDiscGrid

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {α : ℤ} {η : ℝ}

def DiscBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ x ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*x
    let d := Limit.angle L
    ∃ (p : Grids d) (J : ℂ → ℂ),
      LogApprox J ∧ p.Cover (shortDensity m F d) ∧
      |gridSum m n F α L p J| + (ruleCost+logCost) + trimCost + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_discs (h : DiscBands m n F α η) : GridBands m n F α η := by
  intro i x hx
  obtain ⟨p,J,hj,hg,he⟩ := h i x hx
  have hd := (Limit.angle_phase (Limit.angle_ge i.val hx)).1
  refine ⟨p, _, J, hj, (densityCost_pos hd).le, p.of_cover hg, ?_⟩
  rwa [densityCost_eq hd]

end
end VortexM2.BoundaryLog
