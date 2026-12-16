import VortexM2.PanelTraceHorner
import VortexM2.AtlasControl

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Density (pack mass half radix last high)
open Atlas (base vector)
open Wall (Poly)

variable {i : ℕ}

open Atlas (coord)
open Disk (value)

theorem real_step (A : Poly) (x : ℝ) : (deriv (value A) x).im = 0 := by
  induction A with
  | nil => simp [show value [] = fun _ => 0 from rfl]
  | cons a A ih => simp [value_step,Disk.value_real,ih]

theorem coord_step (A : Poly) (i : ℕ) (Z : ℂ) :
    deriv (value (vector A i)) (coord i Z) =
      ((Atlas.radius i:ℂ)*(base A:ℂ))*deriv (Disk.q A) Z := by
  have h1 : HasDerivAt (coord i) (96/(Atlas.radius i:ℂ)) Z := by
    have hh := (((hasDerivAt_const Z (96:ℂ)).mul (hasDerivAt_id Z)).sub
      (hasDerivAt_const Z (Atlas.center i:ℂ))).div_const (Atlas.radius i:ℂ)
    exact hh.congr_deriv (by simp)
  have h2 := (Disk.value_holo (vector A i) (coord i Z)).differentiableAt.hasDerivAt.comp Z h1
  have h3 := (Disk.q_holo A Z).differentiableAt.hasDerivAt.const_mul (96*(base A:ℂ))
  have he : (value (vector A i)) ∘ (coord i) = fun W => 96*(base A:ℂ)*Disk.q A W :=
    funext (Atlas.vector_complex i A)
  rw [he] at h2
  have hp : (Atlas.radius i:ℂ) ≠ 0 := by exact_mod_cast (Atlas.radius_pos i).ne'
  have hh := h2.unique h3
  field_simp at hh
  linear_combination hh / 96

theorem q_step_real (A : Poly) (x : ℝ) : (deriv (Disk.q A) x).im = 0 := by
  have h := real_step (vector A 0) (Atlas.point 0 x)
  rw [← Atlas.coord_real,coord_step] at h
  norm_num [Atlas.radius,Complex.mul_im] at h
  exact h.resolve_left (Atlas.base_pos A).ne'

end
end VortexM2.PanelTrace
