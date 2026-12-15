import VortexM2.SoloMoment

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

def level (s : ℝ) := F s - Real.log (kernelN s (F s))
def exchange (s t : ℝ) := ratio s * w t - ratio t * w s
def smooth (s t : ℝ) := 2 * ratio t * w s *
  (level s - level t + Sector.height 3 (F t) * kernelU s (F s))

/-- The coefficient of the singular logarithms vanishes at t = s. -/
def moment (s t : ℝ) := s * (exchange s t * W s t + smooth s t)
def q (s : ℝ) := ∫ t, moment s t ∂phaseMeasure

theorem diagonal (s : ℝ) : exchange s s = 0 := sub_self _

theorem reverse (s t : ℝ) : W t s = W s t + 2*(level t - level s) := by
  have hm : kernelDminus t (F t) s (F s) = kernelDminus s (F s) t (F t) := by
    unfold kernelDminus
    rw [← neg_sub (F s) (F t),Real.cosh_neg,← neg_sub t s,Real.cos_neg]
  have hp : kernelDplus t (F t) s (F s) = kernelDplus s (F s) t (F t) := by
    unfold kernelDplus
    rw [← neg_sub (F s) (F t),Real.cosh_neg,add_comm t s]
  unfold W kernelW level
  rw [hm,hp]
  ring

theorem moment_eq (e : Low.e3) (s : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 Real.pi) :
    moment s t = scaled s t + Rank.product R v (t,s) := by
  rw [product_apply e ht s]
  change moment s t = scaled s t + -ratio t * (s * (w s *
    (W t s - 2 * Sector.height 3 (F t) * kernelU s (F s))))
  rw [reverse]
  unfold moment exchange smooth scaled
  ring

end
end VortexM2.Solo
