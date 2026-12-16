import VortexM2.BoundaryLogBalanced

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ}

def balancedResidual (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  ∫ s, balancedDensity m F d s ∂phaseMeasure

theorem balanced_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (balancedDensity m F d) phaseMeasure ∧
    balancedResidual m F d = Primitive.total m F d := by
  have hz := correction hm F d
  obtain ⟨hi,he⟩ := residual_eq hm hf hd
  have hj : Integrable (balancedDensity m F d) phaseMeasure := by
    exact (hi.sub hz.1).congr (Filter.Eventually.of_forall (fun _ => sub_sub_cancel _ _))
  refine ⟨hj,?_⟩
  rw [balancedResidual,← he,residual]
  exact (sub_eq_zero.mp ((integral_sub hi hj).symm.trans hz.2)).symm

def BalancedBands (m : ℕ) (F : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    |balancedResidual m F (Limit.angle L)| ≤ ε*(4*Real.pi*L)

theorem balanced_iff (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (ε : ℝ) :
    BalancedBands m F ε ↔ Primitive.Bands m F ε := by
  unfold BalancedBands Primitive.Bands
  refine forall_congr' fun i => forall_congr' fun u => forall_congr' fun hu => ?_
  dsimp only
  rw [(balanced_eq hm hf (Limit.angle_phase (Limit.angle_ge i.val hu))).2]

end
end VortexM2.BoundaryLog
