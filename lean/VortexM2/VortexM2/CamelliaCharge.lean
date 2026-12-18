import VortexM2.CamelliaRotate

open Filter Set
namespace VortexM2.Camellia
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

open Acer (charge moment value linearForm baseInt slopeInt cubicInt)
open Willow (Close same)

def adj (m : ℕ) (y : ℝ) :=
  charge m (Cassis.theta m y) ((Tilia.here m).val y)

def raw (m : ℕ) (e : ℝ) (U : ℂ) :=
  linearForm e (e*((start+96)/2)) U (baseInt m) (slopeInt m) (cubicInt m)

theorem coeff (hm : m ∈ Icc 2 3) :
    ‖(baseInt m:ℂ)‖ ≤ 54 ∧ ‖(slopeInt m:ℂ)‖ ≤ 12 ∧ ‖(cubicInt m:ℂ)‖ ≤ 16 := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> norm_num [baseInt,slopeInt,cubicInt]

theorem raw_eq (m : ℕ) (e : ℝ) (U : ℂ) :
    charge m e U = (96-start)*(raw m e U).re/36 := by
  rw [charge,value,raw,Acer.real_form]
  simp only [Complex.intCast_re]
  ring

theorem raw_error (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖raw m (Cassis.phase y/m) (Maple.vector m F (Cassis.phase y))-
      raw m (Cassis.theta m y) ((Tilia.here m).val y)‖ ≤ 1/10^16 := by
  have he := Cassis.angle_ok hp hy
  have hf := Tilia.direction hp hy false
  have ht := Tilia.direction hp hy true
  have h₂ := (hf.mul hf).add (ht.mul ht)
  have h₃ := ((hf.mul hf).mul hf).add ((ht.mul ht).mul ht)
  have h₀ := same (show ‖(↑((start+96)/2:ℝ):ℂ)‖ ≤ 49 by
    rw [Complex.norm_real,Real.norm_eq_abs];norm_num [Lime.start,abs_le])
  obtain ⟨ha,hb,hc⟩ := coeff hp.order
  have h := ((he.mul h₂).mul ((same ha).add ((he.mul h₀).mul (same hb)))).add
    (((he.mul he).mul h₃).mul (same hc))
  have hh := h.gap
  simp only [raw,linearForm,moment,sq,show ∀ z : ℂ, z^3 = z*z*z by intro z;ring,Complex.ofReal_mul,
    shift,Tilia.turn] at hh ⊢
  exact hh.trans (by norm_num)

theorem adj_error (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |charge m (Cassis.phase y/m) (Maple.vector m F (Cassis.phase y))-adj m y| ≤ 1/10^15 := by
  rw [adj,raw_eq,raw_eq,← sub_div,← mul_sub,← Complex.sub_re,abs_div,abs_mul]
  have hh := (Complex.abs_re_le_norm _).trans (raw_error hp hy)
  have he : |96-start| ≤ 96 := by norm_num [Lime.start,abs_le]
  exact (div_le_div_of_nonneg_right (mul_le_mul he hh (abs_nonneg _) (by norm_num))
    (abs_nonneg _)).trans (by norm_num)

end
end VortexM2.Camellia
