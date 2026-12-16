import VortexM2.PanelTraceHeight

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

def reference (A : Wall.Poly) (m : ℕ) (F : ℝ → ℝ) (Z : ℂ) :=
  2*(origin m F:ℂ) + (1-baseRadius A m Z ^ 2) * (PanelTrace.slope m F:ℂ)

def numerator (A : Wall.Poly) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (Z : ℂ) :=
  (m:ℂ)*(Z*cArm A m 0 Z + (2*(Real.pi:ℂ)-Z)*cArm A m (2*Real.pi) Z - reference A m F Z)
    - (m:ℂ)^2 * vertical m Z (Atlas.graph A Z)^2 * ((areaMean m F-target m α:ℝ):ℂ)

def liftValue (A : Wall.Poly) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (Z : ℂ) :=
  numerator A m F α Z / Z^2

theorem reference_real (hg : Bridge.Frame (Hol.source A) F M) (hd : d ∈ Ioc 0 Real.pi) (m : ℕ) :
    reference A m F d = (constantTerm m F (F d):ℂ) := by
  rw [reference,constantTerm,baseRadius_real hg hd,← Primitive.rad_sq]
  push_cast
  rfl

theorem lift_real (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (α : ℤ) :
    (liftValue A m F α d).re = corrected m F α d := by
  rw [liftValue,numerator,Atlas.graph_real hg hd,vertical_real,reference_real hg hd,
    ← Complex.ofReal_pow d,Complex.div_ofReal_re,Complex.sub_re,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.sub_re,Complex.add_re,
    Complex.re_ofReal_mul,show 2*(Real.pi:ℂ)-d = ((2*Real.pi-d:ℝ):ℂ) by push_cast;rfl,
    Complex.re_ofReal_mul,cArm_real ht hg hm hd (Or.inl rfl),
    cArm_real ht hg hm hd (Or.inr rfl),Complex.ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [corrected,fixed,gain]
  ring

end
end VortexM2.PanelTrace
