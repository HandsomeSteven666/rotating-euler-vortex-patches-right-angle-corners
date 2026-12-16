import VortexM2.ExchangeReflect
import VortexM2.FoldFactors

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Margin (w)
open Clip (limit extra excess)

/-- Antisymmetric coefficient of both clipped logarithms. -/
def changeWeight (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :=
  s * (P s*w m F t-P t*w m F s)

def logPair (F : ℝ → ℝ) (r s t : ℝ) :=
  Real.log (max (kernelDminus s (F s) t (F t)) (limit r)) +
    Real.log (max (kernelDplus s (F s) t (F t)) (limit r))

def kernel (m : ℕ) (F P : ℝ → ℝ) (r p s t : ℝ) :=
  2*(s*P s)*w m F t*(F s + Real.log (max (kernelN t (F t)) (limit p))) -
  2*P t*w m F s*(s*F t + s*Real.log (kernelN s (F s)) - height m (F t)*(s*kernelU s (F s))) -
  changeWeight m F P s t*logPair F r s t

theorem diagonal (m : ℕ) (F P : ℝ → ℝ) (s : ℝ) : changeWeight m F P s s = 0 := by
  rw [changeWeight,sub_self,mul_zero]

theorem decompose (m : ℕ) (F P : ℝ → ℝ) (r p s t : ℝ) :
    Margin.integralTerm m F P s t - kernel m F P r p s t =
      changeWeight m F P s t*excess s r (F s) t (F t) - (s*P s)*extra m F p t := by
  unfold Margin.integralTerm Margin.W Margin.value kernel logPair changeWeight
    kernelW excess extra Clip.drop w
  ring

def Oscillation (m : ℕ) (F P : ℝ → ℝ) (s r b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ t, Regular s t → |t-s| ≤ r → |changeWeight m F P s t| ≤ b

theorem local_error (h : Ridge.Data F) (hs : s ∈ Ioc 0 Real.pi)
    (hr : 0 < r) (hp : 0 < p) (hb : Oscillation m F P s r b) (ht : Regular s t) :
    |Margin.integralTerm m F P s t - kernel m F P r p s t| ≤
      b*cover s r t + |s*P s| * extra m F p t := by
  obtain ⟨he,ha⟩ := support hs hr ht (F s) (F t)
  rw [decompose]
  refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul,abs_of_nonneg
    (Clip.extra_range m h hp ht.1).1]))
  rw [abs_mul,abs_of_nonneg he.1]
  rcases ha with ha|ha
  · exact mul_le_mul (hb.2 _ ht ha) he.2 he.1 hb.1
  rw [ha,mul_zero]
  exact mul_nonneg hb.1 (he.1.trans he.2)

end
end VortexM2.Exchange
