import VortexM2.DozenMoment

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def level (s : ℝ) := old s - Real.log (kernelN s (old s))
def exchange (i : Id) (s t : ℝ) := ratio i s * w t - ratio i t * w s
def smooth (i : Id) (s t : ℝ) := 2 * ratio i t * w s *
  (level s - level t + Sector.height 2 (old t) * kernelU s (old s))

/-- The coefficient of the singular logarithms vanishes at t = s. -/
def moment (i : Id) (s t : ℝ) := s * (exchange i s t * W s t + smooth i s t)
def q (i : Id) (s : ℝ) := ∫ t, moment i s t ∂phaseMeasure

theorem diagonal (i : Id) (s : ℝ) : exchange i s s = 0 := sub_self _

theorem reverse (s t : ℝ) : W t s = W s t + 2*(level t - level s) := by
  have hm : kernelDminus t (old t) s (old s) = kernelDminus s (old s) t (old t) := by
    unfold kernelDminus
    rw [← neg_sub (old s) (old t),Real.cosh_neg,← neg_sub t s,Real.cos_neg]
  have hp : kernelDplus t (old t) s (old s) = kernelDplus s (old s) t (old t) := by
    unfold kernelDplus
    rw [← neg_sub (old s) (old t),Real.cosh_neg,add_comm t s]
  unfold W kernelW level
  rw [hm,hp]
  ring

theorem moment_eq (i : Id) (e : oldMultiplierAbs) (s : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 Real.pi) :
    moment i s t = scaled i s t + Rank.product R (v i) (t,s) := by
  rw [product_apply e i ht s]
  change moment i s t = scaled i s t + -ratio i t * (s * (w s *
    (W t s - 2 * Sector.height 2 (old t) * kernelU s (old s))))
  rw [reverse]
  unfold moment exchange smooth scaled
  ring

end
end VortexM2.Dozen
