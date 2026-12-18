import VortexM2.HazelInputs
import VortexM2.HazelBounds

open Set hiding prod
namespace VortexM2.Hazel
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

variable {tile : Tile}

def reduced (X V T G D H dH : ℂ) := 2+(X*V+T)*(G*D)-(H+dH)

def front (m : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  Willow.first (Stem.poly Willow.digits x) (Alder.vector m x y) (Willow.shiftAt m p y)
    (Willow.factor m x y) (z.d.val x y) (z.d.grad x y)

def back (m : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  reduced (Stem.poly Willow.digits x) (Alder.vector m x y) (Willow.shiftAt m p y)
    (Willow.factor m x y) (z.d.val x y) (z.h.val x y) (z.h.grad x y)

theorem first_ok (hm : m ∈ Icc 2 3) (p : Bool) (hd : valid tile.d = true) :
    Rep (first m p tile) 449 (front m p tile) := by
  have hV := vector_ok hm
  have hB := hV.real growth_ok
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hS := (hB.scale 2).plus hA
  have hL := (slope_ok hm).times (packed_ok hd)
  have hK := hV.times (rate_ok hd)
  apply ((twice_ok.plus (hS.times hL)).plus ((hA.times hK).scale (-1))).congr
  intro x y
  simp only [front,Willow.first,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

theorem second_ok (hm : m ∈ Icc 2 3) (p : Bool) (hd : valid tile.d = true)
    (hh : valid tile.h = true) :
    Rep (second m p tile) 449 (back m p tile) := by
  have hB := (vector_ok hm).real growth_ok
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hL := (slope_ok hm).times (packed_ok hd)
  have hH := ((packed_ok hh).plus (rate_ok hh)).minus 345
  apply ((twice_ok.plus (hA.times hL)).plus hH).congr
  intro x y
  rw [back,reduced,sub_eq_add_neg]

end
end VortexM2.Hazel
