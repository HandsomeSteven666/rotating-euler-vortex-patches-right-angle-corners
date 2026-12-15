import VortexM2.GramCompose

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

def value (F : ℝ → ℝ) (s : ℝ) := F s - Real.log (kernelN s (F s))
def w (m : ℕ) (F : ℝ → ℝ) (s : ℝ) := Sector.weight m (F s)
def W (F : ℝ → ℝ) (s t : ℝ) := kernelW s (F s) t (F t)

def integralTerm (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :=
  s * ((P s * w m F t - P t * w m F s) * W F s t +
    2 * P t * w m F s *
    (value F s - value F t + Sector.height m (F t) * kernelU s (F s)))

def mixed (m : ℕ) (F P : ℝ → ℝ) (s : ℝ) :=
  ∫ t, integralTerm m F P s t ∂phaseMeasure

def base (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) := P s * s * (w m F t * W F s t)

theorem reverse (F : ℝ → ℝ) (s t : ℝ) :
    W F t s = W F s t + 2*(value F t - value F s) := by
  have hm : kernelDminus t (F t) s (F s) = kernelDminus s (F s) t (F t) := by
    unfold kernelDminus
    rw [← neg_sub (F s) (F t),Real.cosh_neg,← neg_sub t s,Real.cos_neg]
  have hp : kernelDplus t (F t) s (F s) = kernelDplus s (F s) t (F t) := by
    unfold kernelDplus
    rw [← neg_sub (F s) (F t),Real.cosh_neg,add_comm t s]
  unfold W kernelW value
  rw [hm,hp]
  ring

theorem integral_eq {P v : ℝ → ℝ} (hv : ∀ t, v t = P t * (t * total m F t))
    (ht : t ∈ Ioc 0 Real.pi) (hn : t * total m F t ≠ 0) (s : ℝ) :
    integralTerm m F P s t = base m F P s t + Rank.product (physical m F) v (t,s) := by
  have he : clampPhase t = (⟨t,ht.1.le,ht.2⟩ : PhaseInterval) :=
    clampPhase_at_interval ⟨t,ht.1.le,ht.2⟩
  have heq : Rank.product (physical m F) v (t,s) = -P t * (s * Low.density m F t s) := by
    rw [Rank.product,he,hv]
    change P t * (t*total m F t) * (- (t*total m F t)⁻¹ * (s * Low.density m F t s)) = _
    rw [← mul_assoc,mul_neg,mul_assoc (P t),mul_inv_cancel₀ hn,mul_one]
  rw [heq]
  change integralTerm m F P s t = base m F P s t + -P t * (s * (w m F s *
    (W F t s - 2 * Sector.height m (F t) * kernelU s (F s))))
  rw [reverse]
  unfold integralTerm base
  ring

end
end VortexM2.Margin
