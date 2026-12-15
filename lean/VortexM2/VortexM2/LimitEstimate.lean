import VortexM2.LimitStep
import VortexM2.LimitPole

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem estimate (hm : 2 ≤ m) (hh : CloseToRay d t) (hs : Regular d s) (hn : 0 < kernelN s y)
    (hu : 0 ≤ kernelU s y) (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    |K m d t s y| ≤ 29/25*d^2*kernelU s y + 60/endpointWeight d*d^2/kernelN s y + drift d t s y := by
  have h := hh.target
  have hp := (Complex.abs_re_le_norm _).trans_eq (pole_quad hn)
  rw [Complex.sub_re] at hp
  have he : |(pole s y ^ 2).re| ≤ 1/(2*kernelN s y) + kernelU s y/2 := by
    rw [← pole_re hn,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hh : 0 ≤ (pole s y).re := by linarith only [hu,pole_re hn]
    rw [abs_le] at hp ⊢
    constructor <;> linarith only [hh,hp.1,hp.2]
  have ha := mul_le_mul_of_nonneg_right (real_shift hm h) hu
  have hb := mul_le_mul (square_step hh) he (abs_nonneg _)
    (mul_nonneg (div_nonneg (by norm_num) hh.pos.le) (sq_nonneg _))
  have hc : |((step d t).re - height m t)*kernelU s y| ≤ d^2/2*kernelU s y := by
    rw [abs_mul,abs_of_nonneg hu]; exact ha
  rw [← abs_mul,one_div,mul_inv] at hb
  have hx := abs_le.mp (cancel h hs hn hr)
  have hl : 60/endpointWeight d ≤ 4/25 := by
    rw [div_le_iff₀ hh.pos]
    linarith only [hh.large]
  have hd := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg d) hu)
  rw [K,abs_le,div_eq_mul_inv _ (kernelN s y)]
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,hx.1,hx.2,hd]

def budget (d s : ℝ) := 60*d^2 + 1500/endpointWeight d*d^2*s⁻¹ + 7500*d^3*(s^2)⁻¹

theorem far (hm : 2 ≤ m) (h : CloseToRay d t) (g : RaySource s y)
    (hs : Regular d s) (hx : 4*d ≤ s) :
    5*s * |weight m y * K m d t s y| ≤ budget d s := by
  have hp := g.angle.1
  have hd := h.phase.1
  have hL := h.pos
  have hn := g.npos
  have hu : 0 ≤ kernelU s y :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr g.lo) hn.le)
  rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  have hh := (mul_le_of_le_one_left (abs_nonneg _) (weight_le m g.lo)).trans
    (estimate hm h hs hn hu (angle_le h.target g hx))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5*s)).trans ?_
  rw [mul_add,mul_add,budget]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_left (flux_ray g) (sq_nonneg d),sq_nonneg d]
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      g.lower) (by positivity : 0 ≤ 5*s)).trans_eq ?_
    field_simp
    ring
  have hc : ‖step d t‖ * ‖pole s y‖ ≤ 15/2*d/s :=
    (mul_le_mul (step_bound h.target).1 (pole_long g) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  unfold drift
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hc 3) (by norm_num : (0:ℝ) ≤ 10/3))
    (by positivity : 0 ≤ 5*s)).trans ?_
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_pos (mul_pos hd hp) 3]

end
end VortexM2.Limit
