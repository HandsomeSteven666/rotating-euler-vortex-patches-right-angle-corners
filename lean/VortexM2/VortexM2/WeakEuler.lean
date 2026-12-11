import VortexM2.CornerChart
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set MeasureTheory
namespace VortexM2
noncomputable section

/-- Counterclockwise Biot–Savart kernel on the plane identified with ℂ.
Division by zero evaluates to zero at the origin, a null set. -/
def biotSavartKernel (z : ℂ) : ℂ :=
  Complex.I * z / ((2 * Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ)

theorem biotSavartKernel_rotates {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    biotSavartKernel (a * z) = a * biotSavartKernel z := by
  unfold biotSavartKernel
  rw [norm_mul, ha, one_mul]
  simp only [div_eq_mul_inv]
  ring

def rotatingSet (D : Set ℂ) (Ω t : ℝ) : Set ℂ :=
  (fun z : ℂ => polarUnit (Ω * t) * z) '' D

def vorticity (D : Set ℂ) (Ω t : ℝ) (z : ℂ) : ℝ :=
  (rotatingSet D Ω t).indicator (fun _ => 1) z

def velocity (D : Set ℂ) (Ω t : ℝ) (z : ℂ) : ℂ :=
  ∫ y in rotatingSet D Ω t, biotSavartKernel (z - y)

def weakIntegrand (D : Set ℂ) (Ω : ℝ) (φ : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  vorticity D Ω p.1 p.2 * fderiv ℝ φ p (1, velocity D Ω p.1 p.2)

/-- Actual distributional vorticity equation on ℝ_t × ℝ², with velocity
computed from the patch, not an equivalent boundary condition assumed. -/
def IsRotatingEulerWeak (D : Set ℂ) (Ω : ℝ) : Prop :=
  (∀ t z, IntegrableOn (fun y => biotSavartKernel (z - y)) (rotatingSet D Ω t)) ∧
  ∀ φ : ℝ × ℂ → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    Integrable (weakIntegrand D Ω φ) (volume.prod volume) ∧
      (∫ p, weakIntegrand D Ω φ p ∂(volume.prod volume)) = 0

theorem rotatingSet_at_time_zero (D : Set ℂ) (Ω : ℝ) :
    rotatingSet D Ω 0 = D := by
  unfold rotatingSet
  have hu : polarUnit (0 : ℝ) = 1 := by apply Complex.ext <;> simp [polarUnit]
  simp [hu]

end
end VortexM2
#print axioms VortexM2.biotSavartKernel_rotates
#print axioms VortexM2.IsRotatingEulerWeak
#print axioms VortexM2.rotatingSet_at_time_zero
