import VortexM2.RowanEncoding
import VortexM2.RowanBounds

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Tile Pair Rep valid fixed_ok rate_ok packed_ok twice_ok)

def velocity (q : Pair) (x y : ℝ) := 8/21*q.grad x y

def frontAt (m : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  normalized (inv x) (vector m x y) (shiftAt m p y) (factor m x y)
    (z.d.val x y) (velocity z.d x y)

def backAt (m : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  smooth (inv x) (vector m x y) (shiftAt m p y) (factor m x y)
    (z.d.val x y) (z.h.val x y) (velocity z.h x y)

variable {tile : Tile}

theorem first_ok (hm : m ∈ Icc 2 3) (p : Bool) (hd : Hazel.valid tile.d = true) :
    Rep (first m p tile) 449 (fun x y => 21*frontAt m p tile x y) := by
  have hV := vec_ok hm
  have hB := hV.raise 121
  have hA := hB.plus ((fixed_ok hm p).real decay_ok)
  have hS := (hB.scale 2).plus hA
  have hL := (factor_ok hm).times (packed_ok hd)
  have hK := hV.times (((rate_ok hd).scale 8).plus ((packed_ok hd).scale (-21)))
  apply (((twice_ok.plus (hS.times hL)).scale 21).plus ((hA.times hK).scale (-1))).congr
  intro x y
  simp only [frontAt,normalized,velocity,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

theorem second_ok (hm : m ∈ Icc 2 3) (p : Bool) (hd : Hazel.valid tile.d = true)
    (hh : Hazel.valid tile.h = true) :
    Rep (second m p tile) 449 (fun x y => 21*backAt m p tile x y) := by
  have hB := (vec_ok hm).raise 121
  have hA := hB.plus ((fixed_ok hm p).real decay_ok)
  have hL := (factor_ok hm).times (packed_ok hd)
  have hH := (((packed_ok hh).scale 21).plus ((rate_ok hh).scale 8)).minus 345
  apply (((twice_ok.plus (hA.times hL)).scale 21).plus hH).congr
  intro x y
  simp only [backAt,smooth,velocity,Int.cast_ofNat]
  ring

end
end VortexM2.Rowan
