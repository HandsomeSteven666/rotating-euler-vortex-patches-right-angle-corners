import VortexM2.TailCoeff
import VortexM2.TailSizes
import VortexM2.TailSum

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {G : ℝ → ℝ} {Y : ℝ}

def mainPart (m : ℕ) (G : ℝ → ℝ) (d r : ℝ) :=
  near m G d r + rate m * momentA m G r - ((G d/d)^2-1)*momentB m G r

theorem main_error (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) (hx : 64*d ≤ r) :
    |Pivot.total m G d - mainPart m G d r| ≤ 600000*(d/r) := by
  have hp := hr.1
  have ha := hd.1
  have h : Point d (G d) := ⟨ha,by linarith [hr.2,Real.pi_lt_four],(hc d hd).1,(hc d hd).2.2⟩
  obtain ⟨hmA,hmB⟩ := bounds m hG hc hr
  have hk := compression hm hd hG hc hr hx
  have he := mul_le_mul (coeff_le hm h) hmA (abs_nonneg _) (by positivity)
  have hf := mul_le_mul (sqPart_le h) hmB (abs_nonneg _) (by positivity)
  rw [← abs_mul] at he hf
  rw [show 160*d*(72/r) = 11520*(d/r) by ring] at hf
  have hh : 30800*d ≤ 123200*(d/r) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (hr.2.trans Real.pi_lt_four.le) ha.le]
  have hu : 0 ≤ d/r := by positivity
  rw [tail] at hk
  rw [mainPart,abs_le]
  constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,
    (abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2,hh,hu]

end
end VortexM2.Tail
