import VortexM2.ExchangePriceSound
import VortexM2.GramArea

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open QPoly

theorem chart_range (hs : s ∈ Ioc 0 Real.pi) : Gram.chart s ∈ Icc (0:ℝ) 1 := by
  have hp := hs.1
  unfold Gram.chart Dozen.coord
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hs.2,Real.pi_lt_d2]

theorem chart_lip (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |Gram.chart s-Gram.chart t| ≤ 64/15*|s-t| := by
  have hp := hs.1
  have hq := ht.1
  have he : Gram.chart s-Gram.chart t = (4/15)*(s-t)/((s+1/4)*(t+1/4)) := by
    unfold Gram.chart Dozen.coord
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/15),
    abs_of_pos (by positivity : 0 < (s+1/4)*(t+1/4))]
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/16)
    (by nlinarith only [hp,hq,mul_pos hp hq] : 1/16 ≤ (s+1/4)*(t+1/4))).trans_eq (by ring)

theorem eval_prices (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) :
    eval (ratioPoly i) (Gram.chart s) = Dozen.ratio i s ∧
    eval (scaledPoly i) (Gram.chart s) = s*Dozen.ratio i s := by
  have he : (65/32)*Gram.chart s-1 = Dozen.arg s := by unfold Gram.chart Dozen.arg;ring
  rw [ratioPoly,scaledPoly,eval_scale,eval_scale,eval_mul,eval_mul,eval_mul,eval_mul,
    Gram.base_eval,he]
  norm_num [eval,Dozen.ratio]
  have hp := hs.1
  unfold Gram.chart Dozen.coord
  constructor <;> field_simp <;> ring

end
end VortexM2.Exchange
