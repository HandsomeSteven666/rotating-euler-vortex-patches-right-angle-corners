import VortexM2.PrimitivePhysical
import VortexM2.OrbitReduce

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem tilt (z : ℂ) :
    Real.tan (z.arg + Real.pi/2) = -z.re/z.im := by
  rw [show z.arg + Real.pi/2 = Real.pi/2 - (-z.arg) by ring,
    Real.tan_pi_div_two_sub,Real.tan_neg,Complex.tan_arg,inv_neg,inv_div,neg_div]

theorem above (hz : z.im < 0) :
    Real.arctan (-z.re/z.im) = z.arg + Real.pi/2 := by
  have hl := Complex.neg_pi_lt_arg z
  have hu := Complex.arg_neg_iff.mpr hz
  rw [← tilt,Real.arctan_tan (by linarith only [hl]) (by linarith only [hu])]

theorem below (hz : 0 < z.im) :
    Real.arctan (-z.re/z.im) = z.arg - Real.pi/2 := by
  have hl : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
    (fun e => hz.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  have hu := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have he : Real.tan (z.arg-Real.pi/2) = -z.re/z.im := by
    rw [show z.arg-Real.pi/2 = z.arg+Real.pi/2-Real.pi by ring,Real.tan_sub_pi,tilt]
  rw [← he,Real.arctan_tan (by linarith only [hl]) (by linarith only [hu])]

theorem branch (c : ℂ) (x : ℝ) :
    c.im*Real.arctan ((x-c.re)/c.im) =
      c.im*((x:ℂ)-c).arg + |c.im| *(Real.pi/2) := by
  rcases lt_trichotomy 0 c.im with h|h|h
  · have he := above (z:=(x:ℂ)-c) (by simp [h])
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_sub,neg_div_neg_eq] at he
    rw [he,abs_of_pos h,mul_add]
  · simp [← h]
  · have he := below (z:=(x:ℂ)-c) (by simp [h])
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_sub,neg_div_neg_eq] at he
    rw [he,abs_of_neg h]
    ring

end
end VortexM2.BoundaryLog
