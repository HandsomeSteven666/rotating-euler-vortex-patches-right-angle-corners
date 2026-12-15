import VortexM2.PivotParts

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem cosh_shift (t y : ℝ) :
    2*decay t*decay y*Real.cosh (t-y) = decay t^2 + decay y^2 := by
  rw [Real.cosh_eq,neg_sub,Real.exp_sub,Real.exp_sub,decay,decay,Real.exp_neg,Real.exp_neg]
  field_simp
  ring

theorem distances (hd : 0 < d) (hs : 0 < s) (t y : ℝ) :
    2*decay t*decay y*kernelDminus d t s y =
      s^2*mag s y + d^2*mag d t - 2*d*s*(re d t*re s y + im d t*im s y) ∧
    2*decay t*decay y*kernelDplus d t s y =
      s^2*mag s y + d^2*mag d t - 2*d*s*(re d t*re s y - im d t*im s y) := by
  have ha : 2*decay t*Real.cosh t = 1 + decay t^2 := by
    simpa [decay,add_comm] using cosh_shift t 0
  have hb : 2*decay y*Real.cosh y = 1 + decay y^2 := by
    simpa [decay,add_comm] using cosh_shift y 0
  have hr := congrArg₂ (· * ·) (re_eq hd t) (re_eq hs y)
  have hi := congrArg₂ (· * ·) (im_eq hd t) (im_eq hs y)
  rw [mag_eq hd,mag_eq hs,kernelDminus,kernelDplus,Real.cos_sub,Real.cos_add,kernelN,kernelN]
  dsimp only at hr hi
  constructor
  · linear_combination cosh_shift t y - ha - hb + 2*hr + 2*hi
  linear_combination cosh_shift t y - ha - hb + 2*hr - 2*hi

def ratio (d t s y : ℝ) := mag d t / mag s y
def axial (d t s y : ℝ) := d/s * ratio d t s y - re d t * fluxPart s y
def cross (d t s y : ℝ) := 2*im d t*im s y / mag s y
def quad (d t s y : ℝ) := 2*ratio d t s y + axial d t s y ^ 2 - cross d t s y ^ 2
def lin (d t s y : ℝ) := 2*re d t*fluxPart s y - d/s*quad d t s y

theorem split (hd : 0 < d) (hs : 0 < s) (hn : 0 < kernelN s y) (t : ℝ) :
    decay t * kernelDminus d t s y / kernelN s y =
      1 + d/s*(axial d t s y - cross d t s y) ∧
    decay t * kernelDplus d t s y / kernelN s y =
      1 + d/s*(axial d t s y + cross d t s y) := by
  have hv := mag_pos hs hn
  have he (D : ℝ) : decay t*D/kernelN s y =
      2*decay t*decay y*D/(s^2*mag s y) := by
    rw [mag_eq hs]
    have hy := decay_pos y
    field_simp
    ring
  rw [he,he (kernelDplus d t s y),(distances hd hs t y).1,(distances hd hs t y).2]
  unfold axial cross ratio fluxPart
  constructor <;> field_simp <;> ring

theorem product (hd : 0 < d) (hs : 0 < s) (hn : 0 < kernelN s y) (t : ℝ) :
    1 - d/s*lin d t s y = (decay t * kernelDminus d t s y / kernelN s y) *
      (decay t * kernelDplus d t s y / kernelN s y) := by
  rw [(split hd hs hn t).1,(split hd hs hn t).2]
  unfold lin quad
  generalize cross d t s y = v
  unfold axial
  ring

end
end VortexM2.Pivot
