import VortexM2.AcerCoeff

open Filter Set
namespace VortexM2.Acer
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ baseInt₀ R₀ V₀ : ℂ}

def baseInt (m : ℕ) : ℤ := if m = 2 then -36 else 54
def slopeInt (m : ℕ) : ℤ := if m = 2 then -9 else 12
def cubicInt (m : ℕ) : ℤ := if m = 2 then 9 else -16

def value (m : ℕ) (e h : ℝ) (U : ℂ) : ℝ :=
  (e*(moment 2 U).re*(Acer.baseInt m+h*Acer.slopeInt m)+e^2*(moment 3 U).re*Acer.cubicInt m)/36

theorem imaginary (n : ℕ) (U : ℂ) : (moment n U).im = 0 := by
  have he : moment n U = conj ((-U)^n)+(-U)^n := by simp [moment,Maple.pick]
  rw [he,Complex.add_im,Complex.conj_im,neg_add_cancel]

theorem real_form (e h : ℝ) (U a b c : ℂ) :
    (linearForm e h U a b c).re =
      e*(moment 2 U).re*(a.re+h*b.re)+e^2*(moment 3 U).re*c.re := by
  rw [linearForm,← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,imaginary,mul_zero,zero_mul,zero_add,add_zero,sub_zero]

theorem collapse (hm : m ∈ Icc 2 3) (F : ℝ → ℝ) (d x : ℝ) :
    extra m F d x = value m (d/m) (d/m*x) (Maple.vector m F d) := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · simp only [extra,show 2-1 = (1:ℕ) by decide,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,predicted]
    rw [as_form,coefficients_two,real_form]
    norm_num [value,Acer.baseInt,Acer.slopeInt,Acer.cubicInt,Complex.div_ofNat_re]
    ring
  simp only [extra,show 3-1 = (2:ℕ) by decide,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,predicted,← Complex.add_re]
  rw [sum_form,real_form]
  norm_num [value,Acer.baseInt,Acer.slopeInt,Acer.cubicInt,Complex.div_ofNat_re]
  ring

end
end VortexM2.Acer
