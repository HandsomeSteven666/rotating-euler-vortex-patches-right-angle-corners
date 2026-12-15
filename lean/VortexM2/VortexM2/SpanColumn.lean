import VortexM2.SpanWeight
import VortexM2.AxisTail

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def last (d z a s : ℝ) := column d a 1500 s - (4-29/25*z)*d^2

theorem old_lower (hs : s ∈ Ioc 0 Real.pi) : 3/5*s^2 ≤ kernelN s (Scalar.old s) := by
  have hp := hs.1
  have ho : 9/10*s ≤ Scalar.old s := by
    rcases le_total s (4/5) with h|h
    · linarith only [Ceiling.short ⟨hp,h⟩,hp]
    linarith only [Ceiling.tall hs h,(Wall.qrange (Ioc_subset_Icc_self hs)).1]
  have he := kernelN_angular_minorant (s:=s) (y:=0) (by rw [abs_of_pos hp];exact hs.2)
  have hh : 1/5 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  rw [kernelN,Real.cosh_zero] at he
  rw [kernelN]
  linarith only [Wedge.cosh_low (Scalar.old s),pow_le_pow_left₀ (by positivity) ho 2,
    (mul_le_mul_of_nonneg_right hh (sq_nonneg s)).trans he,sq_nonneg s]

theorem norm_scaled (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (he : s * weight m y * kernelU s y ≤ z)
    (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    s * |weight m y * K m d t s y| ≤
      29/25*z*d^2 + s*(4/25*d^2/kernelN s y) + s*drift d t s y := by
  have hn := g.npos
  have hz : 0 ≤ kernelU s y :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr g.pos) hn.le)
  have hw : 0 ≤ weight m y := (Real.exp_pos _).le
  have hv := weight_le m g.pos
  have hp := g.angle.1
  rw [abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (estimate hm h hs hn hz hr) hw) hp.le).trans ?_
  have hd : 0 ≤ drift d t s y := by unfold drift;positivity
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d),sq_nonneg d,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hv) hp.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (show 0 ≤ 4/25*d^2/kernelN s y by positivity)
      hv) hp.le]

theorem scaled_le {k c : ℝ} (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (he : s * weight m y * kernelU s y ≤ z)
    (hk : 0 < k) (hk' : k*s^2 ≤ kernelN s y) (ha : 4/25 ≤ a*k)
    (hc : ‖step d t‖ * ‖pole s y‖ ≤ c*d/s) (hv : c*d/s ≤ 3/5) (hb : 10/3*c^3 ≤ b) :
    s * |weight m y * K m d t s y| ≤ 29/25*z*d^2 + a*d^2*s⁻¹ + b*d^3*(s^2)⁻¹ := by
  have hp := g.angle.1
  have hd := h.arg.1
  refine (norm_scaled hm h g hs he (hc.trans hv)).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hk')
      hp.le).trans ?_
    rw [← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (d*s))]
  unfold drift
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hc 3) (by norm_num : (0:ℝ)≤10/3)) hp.le).trans ?_
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_pos (mul_pos hd hp) 3).le]


theorem last_le {k : ℝ} (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (he : s * weight m y * kernelU s y ≤ z)
    (hk : 0 < k) (hk' : k*s^2 ≤ kernelN s y) (ha : 4/25 ≤ a*k) (h1 : 1/100 ≤ s) :
    s * |weight m y * K m d t s y| ≤ last d z a s := by
  have hp := g.angle.1
  have hd := h.arg.1
  refine (scaled_le (c:=15/2) (b:=1500) hm h g hs he hk hk' ha
    ((mul_le_mul (step_bound h).1 g.pole_long (norm_nonneg _) (by positivity)).trans_eq
      (by ring)) ?_ (by norm_num)).trans_eq (by unfold last column; ring)
  rw [div_le_iff₀ hp]
  linarith only [h.arg.2,h1]

end
end VortexM2.Span
