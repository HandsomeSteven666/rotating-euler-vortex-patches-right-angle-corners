import VortexM2.AxisTarget
import VortexM2.AxisTaylor

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem step_bound (h : Target d t) :
    ‖step d t‖ ≤ 3/2*d ∧ |(step d t ^ 2).re| ≤ 4/25*d^2 := by
  obtain ⟨ha,hb⟩ := real_range h
  obtain ⟨hx,hy⟩ := imag_range h
  have hd := h.arg.1
  have hr := pow_le_pow_left₀ (by positivity) ha 2
  have hi := pow_le_pow_left₀ (by positivity) hx 2
  have hr' := pow_le_pow_left₀ ((show 0 ≤ 989/1000*d by positivity).trans ha) hb 2
  have hi' := pow_le_pow_left₀ ((show 0 ≤ 999/1000*d by positivity).trans hx) hy 2
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linarith only [hr',hi',sq_nonneg d]
  rw [pow_two,Complex.mul_re,abs_le]
  constructor <;> linarith only [hr,hi,hr',hi',sq_nonneg d]

def drift (d t s y : ℝ) := 10/3 * (‖step d t‖ * ‖pole s y‖)^3

theorem cancel (h : Target d t) (hs : Regular d s) (hn : 0 < kernelN s y)
    (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    |kernelW d t s y - (2*(step d t).re*kernelU s y +
      2*(step d t ^ 2).re*(pole s y ^ 2).re)| ≤ drift d t s y := by
  rw [pair h.incl hs,neg_step,← pole_re hn]
  convert pair_bound hr using 1
  ring

theorem estimate (hm : 2 ≤ m) (h : Target d t) (hs : Regular d s) (hn : 0 < kernelN s y)
    (hu : 0 ≤ kernelU s y) (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    |K m d t s y| ≤ 29/25*d^2*kernelU s y + 4/25*d^2/kernelN s y + drift d t s y := by
  have hp := (Complex.abs_re_le_norm _).trans_eq (pole_quad hn)
  rw [Complex.sub_re] at hp
  have he : |(pole s y ^ 2).re| ≤ 1/(2*kernelN s y) + kernelU s y/2 := by
    rw [← pole_re hn,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hh : 0 ≤ (pole s y).re := by linarith only [hu,pole_re hn]
    rw [abs_le] at hp ⊢
    constructor <;> linarith only [hh,hp.1,hp.2]
  have ha := mul_le_mul_of_nonneg_right (real_shift hm h) hu
  have hb := mul_le_mul (step_bound h).2 he (abs_nonneg _) (by positivity)
  have hc : |((step d t).re - height m t)*kernelU s y| ≤ d^2/2*kernelU s y := by
    rw [abs_mul,abs_of_nonneg hu]; exact ha
  rw [← abs_mul,one_div,mul_inv] at hb
  have hx := abs_le.mp (cancel h hs hn hr)
  rw [K,abs_le,div_eq_mul_inv _ (kernelN s y)]
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,hx.1,hx.2]

end
end VortexM2.Axis
