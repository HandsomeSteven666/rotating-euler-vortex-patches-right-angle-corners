import VortexM2.BoundaryLogAdaptiveGrid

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

def samples (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (i : Fin 7) (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :=
  gridSum m n F α (2^i.val*x)
    (adaptive (Limit.angle_phase (Limit.angle_ge i.val hx)) (band_floor i hx)) snapped

def SampleBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ x : ℝ, ∀ hx : x ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*x
    let d := Limit.angle L
    |samples m n F α i x hx| + 1101/10^21 + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_samples (h : SampleBands m n F α η) : WidthBands m n F α η := by
  intro i x hx
  have hd := Limit.angle_phase (Limit.angle_ge i.val hx)
  have ha := band_floor i hx
  refine ⟨adaptive hd ha,adaptive_fits hd ha,?_⟩
  rw [add_assoc _ (ruleCost+logCost) trimCost,
    show ruleCost+logCost+trimCost = 1101/10^21 by norm_num [ruleCost,logCost,trimCost]]
  exact h i x hx

end
end VortexM2.BoundaryLog
