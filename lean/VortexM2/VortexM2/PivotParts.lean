import VortexM2.AxisPole

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def decay (t : ℝ) := Real.exp (-t)
def cusp (d : ℝ) := (1-Real.cos d)/d^2
def slope (d t : ℝ) := (1-decay t)/d
def re (d t : ℝ) := slope d t + d*decay t*cusp d
def im (d t : ℝ) := decay t*(Real.sin d/d)
def mag (d t : ℝ) := (slope d t)^2 + 2*decay t*cusp d
def fluxPart (d t : ℝ) := 2*re d t/mag d t

theorem re_eq (hd : 0 < d) (t : ℝ) : d * re d t = 1-decay t*Real.cos d := by
  unfold re slope cusp
  field_simp
  ring

theorem im_eq (hd : 0 < d) (t : ℝ) : d * im d t = decay t*Real.sin d := by
  unfold im
  field_simp

theorem mag_eq (hd : 0 < d) (t : ℝ) : d^2 * mag d t = 2*decay t*kernelN d t := by
  unfold mag slope cusp kernelN
  have he : 2*decay t*Real.cosh t = 1 + (decay t)^2 := by
    rw [Real.cosh_eq,decay,Real.exp_neg]
    field_simp
    ring
  field_simp
  linarith only [he]

theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _

theorem mag_pos (hs : 0 < s) (hn : 0 < kernelN s y) : 0 < mag s y :=
  pos_of_mul_pos_right (by rw [mag_eq hs];exact mul_pos (mul_pos two_pos (decay_pos _)) hn)
    (sq_nonneg s)

theorem flux_eq (hs : 0 < s) (hn : 0 < kernelN s y) : fluxPart s y = s * kernelU s y := by
  rw [fluxPart,div_eq_iff (mag_pos hs hn).ne']
  apply mul_left_cancel₀ hs.ne'
  rw [show s*(s*kernelU s y*mag s y) = kernelU s y*(s^2*mag s y) by ring,
    mag_eq hs,mul_left_comm s,re_eq hs,kernelU]
  have he : decay y * (Real.cosh y + Real.sinh y) = 1 := by
    rw [Real.cosh_add_sinh,decay,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [add_mul,div_mul_eq_mul_div,show Real.sinh y*(2*decay y*kernelN s y) =
    Real.sinh y*(2*decay y)*kernelN s y by ring,mul_div_cancel_right₀ _ hn.ne',kernelN]
  linarith only [he]

end
end VortexM2.Pivot
