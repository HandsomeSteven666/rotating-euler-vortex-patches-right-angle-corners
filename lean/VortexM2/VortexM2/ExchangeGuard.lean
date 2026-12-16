import VortexM2.ExchangeNormalFlux
import VortexM2.ExchangeCapLog
import VortexM2.ExchangeSmooth
import VortexM2.BridgeProfile

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Margin (w)

def shape2 (s : ℝ) :=
  (1-s/(2*Real.pi))*(1-centerZ s*centerPolynomial oldCoefficients (centerZ s))
def shape3 (s : ℝ) := (1-s/(2*Real.pi))*mellinQ Bridge.P3 (centerZ s)

theorem shape_two (hs : s ∈ Ioc 0 Real.pi) : s*shape2 s = Scalar.old s := by
  rw [show Scalar.old s = candidateProfile oldCoefficients s from
    clampedCandidate_matches _ ⟨s,hs.1.le,hs.2⟩,candidateProfile,centerA,shape2]
  ring

theorem shape_three (hs : s ∈ Ioc 0 Real.pi) : s*shape3 s = Solo.F s := by
  rw [Bridge.frame3.graph s hs,centerA,shape3]
  ring

def stableBack (m : ℕ) (F q : ℝ → ℝ) (s t : ℝ) :=
  w m F s*(s*logPair F (cut m) s t-2*(s*F t+s*Real.log (max (kernelN s (F s)) (Clip.limit guard))-
    height m (F t)*normalFlux s (F s) (q s)))

def stable (m : ℕ) (F q P : ℝ → ℝ) (s t : ℝ) :=
  P s*front m F (cut m) (corner m) s t + P t*stableBack m F q s t

variable {q : ℝ → ℝ}

theorem stable_diff (m : ℕ) (P : ℝ → ℝ) (hs : s ∈ Ioc 0 Real.pi) (he : s*q s = F s) (t : ℝ) :
    kernel m F P (cut m) (corner m) s t - stable m F q P s t =
      2*P t*w m F s*(s*Clip.drop guard (kernelN s (F s))) := by
  rw [kernel_pair,stable,stableBack,back,normal_flux hs.1 he,Clip.drop]
  ring

theorem stable_gap (m : ℕ) (hf : Ridge.Data F) (hs : s ∈ Ioc 0 Real.pi) (he : s*q s = F s)
    (hc : |P t| ≤ 12615) :
    |kernel m F P (cut m) (corner m) s t-stable m F q P s t| ≤ fee := by
  have hv := drop_radius hs (show 0 < guard by unfold guard;positivity) (F s)
  have hw : 0 < w m F s := Real.exp_pos _
  rw [stable_diff m _ hs he,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos hw,
    abs_of_nonneg hv.1]
  have ht := mul_le_of_le_one_right (mul_nonneg two_pos.le (abs_nonneg (P t)))
    (show w m F s ≤ 1 from weight_le m (hf.range s hs).1)
  exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hc two_pos.le))
    hv.2 hv.1 (by norm_num)).trans_eq (by unfold fee;ring)

end
end VortexM2.Exchange
