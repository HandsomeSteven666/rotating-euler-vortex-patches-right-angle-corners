import VortexM2.BoundaryLogBranch

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

def value (c : ℂ) (x w : ℝ) : ℝ :=
  (((x:ℂ)^2 - w*c^2)*Complex.log ((x:ℂ)-c)).re

theorem norm_sq (c : ℂ) (x : ℝ) :
    ‖(x:ℂ)-c‖^2 = c.im^2+(x-c.re)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem real_part (c : ℂ) (x w : ℝ) :
    2*value c x w =
      (x^2-w*(c.re^2-c.im^2))*Real.log (c.im^2+(x-c.re)^2) +
      4*w*c.re*c.im*((x:ℂ)-c).arg := by
  rw [value,Complex.mul_re,Complex.log_re,Complex.log_im,← norm_sq,Real.log_pow,
    Nat.cast_ofNat]
  simp only [pow_two,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def offset (c : ℂ) :=
  (3*c.re^2-c.im^2)/2 + c.re*|c.im| *Real.pi

theorem translated (c : ℂ) (x : ℝ) :
    Primitive.translated c.re c.im x = value c x 1 - x^2/2 - c.re*x + offset c := by
  have he := real_part c x 1
  have ht := branch c x
  rw [Primitive.translated,Primitive.linearAnti,Primitive.logAnti,offset]
  linear_combination -he / 2 + 2*c.re*ht

theorem split (c : ℂ) (x w : ℝ) :
    value c x w = w * value c x 1 +
      (1-w)/2*x^2*Real.log (c.im^2+(x-c.re)^2) := by
  linear_combination (real_part c x w)/2 - w/2*(real_part c x 1)

end
end VortexM2.BoundaryLog
