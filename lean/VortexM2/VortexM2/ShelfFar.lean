import VortexM2.ShelfIntegral
import VortexM2.SpanMass

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis

def far (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  d^2 * value m F s + 1500*d^3*(s^2)⁻¹

theorem rem_bound (h : Target d t) (g : Source m s y) (hs : 1/100 ≤ s) :
    ‖step d t‖ * ‖pole s y‖ ≤ 3/5 ∧
    s*drift d t s y ≤ 1500*d^3*(s^2)⁻¹ := by
  have hp := g.angle.1
  have hd := h.arg.1
  have hv : ‖step d t‖ * ‖pole s y‖ ≤ 15/2*d/s :=
    (mul_le_mul (step_bound h).1 g.pole_long (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨hv.trans ?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [h.arg.2,hs]
  unfold drift
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hv 3) (by norm_num : (0:ℝ)≤10/3)) hp.le).trans ?_
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_pos (mul_pos hd hp) 3]

theorem far_bound (hm : 2 ≤ m) (h : Target d t) (g : Source m s (F s))
    (hs : Regular d s) (hx : 1/100 ≤ s) :
    s * |weight m (F s) * K m d t s (F s)| ≤ far m F d s := by
  obtain ⟨hr,he⟩ := rem_bound h g hx
  have hu : 0 ≤ kernelU s (F s) := add_nonneg zero_le_one
    (div_nonneg (Real.sinh_nonneg_iff.mpr g.pos) g.npos.le)
  have hp := g.angle.1
  have hw : 0 ≤ weight m (F s) := (Real.exp_pos _).le
  have hk : 0 ≤ drift d t s (F s) := by unfold drift;positivity
  rw [abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (estimate hm h hs g.npos hu hr) hw) hp.le).trans ?_
  unfold far value flux
  have hh := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hk (weight_le m g.pos)) hp.le).trans he
  linear_combination hh

theorem far_price (h : Prism.Order m F) (hd : d ∈ Ioc 0 (1/1000000)) :
    IntervalIntegrable (far m F d) volume (1/100) Real.pi ∧
    (∫ s in ((1:ℝ)/100)..Real.pi, far m F d s) ≤
      ((cost m:ℝ)/100+3/20)*d^2 := by
  obtain ⟨hi,he⟩ := fee h
  obtain ⟨_,hj,hb⟩ := Tip.powers (by norm_num : (0:ℝ)<1/100) Real.pi_pos
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  unfold far
  rw [intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d),
    mul_le_mul_of_nonneg_left hb (pow_nonneg hd.1.le 3),mul_le_mul_of_nonneg_right hd.2 (sq_nonneg d)]

end
end VortexM2.Shelf
