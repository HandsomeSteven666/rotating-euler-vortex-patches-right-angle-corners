import VortexM2.CytisusLogs
import VortexM2.AraliaForm

open Filter Set
namespace VortexM2.Cytisus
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

open Aralia (view pair pair_ok first first_ok)
open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)
def hi (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := (Aster.data m p).top
  let V := (roof m).val y
  let T := Aster.turn m p y
  form (V+T) V (v.d.val y) (view (endp m p) y) (longTurn m p y) (v.h.val y)

def hiCode (m : ℕ) (p : Bool) :=
  let v := (Aster.data m p).top
  let T := turn m p
  formula (add (upper m) T) (upper m) (pair v.d)
    (first (endp m p)) (largeTurn m p) (pair v.h)

theorem hi_ok (m : ℕ) (p : Bool) : Represents (hiCode m p) (2^515) (hi m p) := by
  exact formula_ok (add_ok (upper_ok m) (turn_ok m p)) (upper_ok m)
    (pair_ok _) (first_ok _) (largeTurn_ok m p) (pair_ok _)

def lo (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Aster.data m p
  let V := Aster.low m y
  let T := Aster.turn m p y
  form (V+2*T) V (v.left.d.val y-v.right.d.val y) (delta m p y)
    (4*T) (v.left.h.val y-v.right.h.val y)

def loCode (m : ℕ) (p : Bool) :=
  let v := Aster.data m p
  let V := pair (Aster.half m)
  let T := turn m p
  formula (add V (mul T 2)) V (sub (pair v.left.d) (pair v.right.d))
    (deltaCode m p) (mul T 4) (sub (pair v.left.h) (pair v.right.h))

theorem lo_ok (m : ℕ) (p : Bool) : Represents (loCode m p) (2^515) (lo m p) := by
  have ht := int_ok (turn_ok m p) 2
  have hu := int_ok (turn_ok m p) 4
  rw [Int.cast_ofNat] at ht hu
  exact formula_ok (add_ok (pair_ok (Aster.half m)) ht) (pair_ok (Aster.half m))
    (sub_ok (pair_ok _) (pair_ok _)) (deltaCode_ok m p) hu (sub_ok (pair_ok _) (pair_ok _))

end
end VortexM2.Cytisus
