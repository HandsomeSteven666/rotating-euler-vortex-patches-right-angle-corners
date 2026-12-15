import VortexM2.AxisSource

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def column (d a b s : ℝ) := 4*d^2 + a*d^2*s⁻¹ + b*d^3*(s^2)⁻¹

theorem norm_estimate (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    s * |weight m y * K m d t s y| ≤
      4*d^2 + s*(4/25*d^2/kernelN s y) + s*drift d t s y := by
  have hn := g.npos
  have hz : 0 ≤ kernelU s y :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr g.pos) hn.le)
  have hw : 0 ≤ weight m y := (Real.exp_pos _).le
  have hv := weight_le m g.pos
  have hp := g.angle.1
  rw [abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (estimate hm h hs hn hz hr) hw) hp.le).trans ?_
  have he := flux_far g.angle hn g.pos g.speed
  have hd : 0 ≤ drift d t s y := by unfold drift;positivity
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d),sq_nonneg d,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hv) hp.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (show 0 ≤ 4/25*d^2/kernelN s y by positivity)
      hv) hp.le]

theorem column_le {k c : ℝ} (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hk : 0 < k) (hk' : k*s^2 ≤ kernelN s y) (ha : 4/25 ≤ a*k)
    (hc : ‖step d t‖ * ‖pole s y‖ ≤ c*d/s) (hv : c*d/s ≤ 3/5) (hb : 10/3*c^3 ≤ b) :
    s * |weight m y * K m d t s y| ≤ column d a b s := by
  have hp := g.angle.1
  have hd := h.arg.1
  refine (norm_estimate hm h g hs (hc.trans hv)).trans (add_le_add (add_le_add le_rfl ?_) ?_)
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

theorem first_column (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (h1 : 2*d ≤ s) (h2 : s ≤ 1/100) :
    s * |weight m y * K m d t s y| ≤ column d (17/100) 5 s := by
  have hp := g.angle.1
  have hd := h.arg.1
  refine column_le (c:=9/8) hm h g hs (by norm_num) (g.tight h2) (by norm_num)
    ((mul_le_mul (step_bound h).1 (g.pole_short h2) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)) ?_ (by norm_num)
  rw [div_le_iff₀ hp]
  linarith only [hd,h1]

theorem last_column (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (h1 : 1/100 ≤ s) :
    s * |weight m y * K m d t s y| ≤ column d (11/20) 1500 s := by
  have hp := g.angle.1
  have hd := h.arg.1
  refine column_le (c:=15/2) hm h g hs (by norm_num) g.lower (by norm_num)
    ((mul_le_mul (step_bound h).1 g.pole_long (norm_nonneg _) (by positivity)).trans_eq
      (by ring)) ?_ (by norm_num)
  rw [div_le_iff₀ hp]
  linarith only [h.arg.2,h1]

end
end VortexM2.Axis
