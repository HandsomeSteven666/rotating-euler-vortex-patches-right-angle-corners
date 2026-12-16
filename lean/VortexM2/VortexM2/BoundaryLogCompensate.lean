import VortexM2.BoundaryLogResidual

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def delta (u c : ℂ) (r : ℝ) := Complex.log ((r:ℂ)-u*c) - Complex.log ((r:ℂ)-c)

def piece (u c : ℂ) (r : ℝ) :=
  ((r:ℂ)^2-(u*c)^2)*delta u c r - (1-u)*c*((r:ℂ)+c)

def paired (u c : ℂ) (r : ℝ) :=
  (piece u c r + piece (conj u) c r + 4*(u.im:ℂ)^2*c^2*Complex.log ((r:ℂ)-c)).re

theorem quad (u : ℂ) (hw : w = u.re^2+u.im^2) :
    2*(w:ℂ)-u^2-(conj u)^2 = 4*(u.im:ℂ)^2 := by
  rw [hw]
  apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem raw (u c : ℂ) (r : ℝ) (hw : w = u.re^2+u.im^2) :
    ((r:ℂ)^2-(u*c)^2)*Complex.log ((r:ℂ)-u*c) +
      ((r:ℂ)^2-(conj u*c)^2)*Complex.log ((r:ℂ)-conj u*c) -
      2*(((r:ℂ)^2-w*c^2)*Complex.log ((r:ℂ)-c)) =
      piece u c r + piece (conj u) c r + 4*(u.im:ℂ)^2*c^2*Complex.log ((r:ℂ)-c) +
      2*(1-(u.re:ℂ))*((r:ℂ)*c+c^2) := by
  have h : u + conj u = 2*(u.re:ℂ) := by
    apply Complex.ext <;> simp
    ring
  unfold piece delta
  rw [← quad u hw]
  linear_combination -c*((r:ℂ)+c)*h

theorem unpack (u c : ℂ) (r : ℝ) (hw : w = u.re^2+u.im^2) :
    value (u*c) r 1 + value (conj u*c) r 1 - 2*value c r w =
      paired u c r + 2*(1-u.re)*(r*c.re+(c^2).re) := by
  have h := congrArg Complex.re (raw u c r hw)
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.sub_re,Complex.add_re,
    Complex.re_ofReal_mul,Complex.add_re,
    ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.add_re ((r:ℂ)*c) (c^2),Complex.re_ofReal_mul] at h
  simpa only [value,paired,Complex.ofReal_one,one_mul] using h

end
end VortexM2.BoundaryLog
