import VortexM2.LarchEncoding

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Tile Rep valid fixed_ok rate_ok packed_ok twice_ok)

variable {tile : Tile}

def frontAt (m : ℕ) (b p : Bool) (z : Tile) (x y : ℝ) :=
  Willow.first (Stem.poly (coeff b) x) (vector m b x y) (shiftAt m p y)
    (factor m b x y) (z.d.val x y) (z.d.grad x y)

def backAt (m : ℕ) (b p : Bool) (z : Tile) (x y : ℝ) :=
  Hazel.reduced (Stem.poly (coeff b) x) (vector m b x y) (shiftAt m p y)
    (factor m b x y) (z.d.val x y) (4*z.h.val x y) (4*z.h.grad x y)

theorem first_ok (hm : m ∈ Icc 2 3) (b p : Bool) (hd : valid tile.d = true) :
    Rep (first m b p tile) 449 (frontAt m b p tile) := by
  have hV := vec_ok hm b
  have hB := hV.real (growth_ok b)
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hS := (hB.scale 2).plus hA
  have hL := (slope_ok hm b).times (packed_ok hd)
  have hK := hV.times (rate_ok hd)
  apply ((twice_ok.plus (hS.times hL)).plus ((hA.times hK).scale (-1))).congr
  intro x y
  simp only [frontAt,Willow.first,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

set_option exponentiation.threshold 2048 in
theorem quadruple {z : Hazel.Code} {f : ℝ → ℝ → ℂ} (h : Rep z 104 f) :
    Rep (z.scale (-(2^347))) 449 (fun x y => -(4*f x y)) := by
  constructor
  · apply (h.re.scale (-(2^347))).congr
    intro x y
    rw [Complex.neg_re,Complex.mul_re]
    push_cast
    norm_num
    ring
  · apply (h.im.scale (-(2^347))).congr
    intro x y
    rw [Complex.neg_im,Complex.mul_im]
    push_cast
    norm_num
    ring

theorem second_ok (hm : m ∈ Icc 2 3) (b p : Bool) (hd : valid tile.d = true)
    (hh : valid tile.h = true) :
    Rep (second m b p tile) 449 (backAt m b p tile) := by
  have hB := (vec_ok hm b).real (growth_ok b)
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hL := (slope_ok hm b).times (packed_ok hd)
  have hH := quadruple ((packed_ok hh).plus (rate_ok hh))
  apply ((twice_ok.plus (hA.times hL)).plus hH).congr
  intro x y
  rw [backAt,Hazel.reduced,sub_eq_add_neg,mul_add (4:ℂ)]

end
end VortexM2.Larch
