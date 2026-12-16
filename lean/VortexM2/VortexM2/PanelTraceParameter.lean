import VortexM2.PanelTraceNumerator

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

set_option exponentiation.threshold 512 in
theorem lift_bound (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : 1/2^200 ≤ d) (hz : ‖Z-d‖ ≤ tube d)
    (ha : |areaMean m F-target m α| ≤ slack) : ‖liftValue A m F α Z‖ ≤ 2^438 := by
  have hp : (1:ℝ)/2^201 ≤ ‖Z‖ := by linarith only [hl,(tube_abs hd hz).1]
  rw [liftValue,norm_div,norm_pow]
  refine (div_le_div₀ (by positivity : (0:ℝ) ≤ 2^36) (numerator_bound ht hg hm hd hz ha)
    (by positivity : (0:ℝ) < ((1:ℝ)/2^201)^2) (pow_le_pow_left₀ (by positivity) hp 2)).trans ?_
  norm_num

def phase (Z : ℂ) := (Real.pi:ℂ)*Complex.exp (1-Z)
def spanL (L : ℝ) : ℝ := 1/(64*aperture (Limit.angle L)^2)

theorem phase_real (L : ℝ) : phase L = (Limit.angle L:ℂ) := by
  rw [phase,Limit.angle,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_one]

theorem span_small (L : ℝ) : spanL L ≤ 1/2 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) (aperture_range (Limit.angle L)).1 2
  exact one_div_le_one_div_of_le two_pos (by linarith only [hp])

theorem span_min (L : ℝ) : 1/2^20 ≤ spanL L := by
  have he := ap_pos (Limit.angle L)
  have hp := pow_le_pow_left₀ he.le (aperture_range (Limit.angle L)).2 2
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hp])

theorem phase_near (hl : 1 ≤ L) (hz : ‖Z-L‖ < spanL L) :
    ‖phase Z-Limit.angle L‖ < tube (Limit.angle L) := by
  have hd := (Limit.angle_phase hl).1
  have he : phase Z-Limit.angle L = (Limit.angle L:ℂ)*(Complex.exp ((L:ℂ)-Z)-1) := by
    rw [← phase_real,phase,phase,mul_sub,mul_one,mul_assoc,← Complex.exp_add]
    rw [show 1-(L:ℂ)+(L-Z)=1-Z by ring]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hh := Complex.norm_exp_sub_one_le (show ‖(L:ℂ)-Z‖ ≤ 1 by
    rw [norm_sub_rev];linarith only [hz,span_small L])
  rw [norm_sub_rev (L:ℂ)] at hh
  refine (mul_lt_mul_of_pos_left (hh.trans_lt (mul_lt_mul_of_pos_left hz two_pos)) hd).trans_eq ?_
  unfold spanL tube
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end VortexM2.PanelTrace
