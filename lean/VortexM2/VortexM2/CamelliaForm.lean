import VortexM2.PlatanusModels
import VortexM2.CatalpaIntegral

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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)
open Cypress (code code_ok pair pair_ok first first_ok view)
open Platanus (turn turn_ok upper upper_ok endp delta delta_ok deltaCode deltaCode_ok finalLog)
def hi (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := (Tilia.data m p).top
  let V := Tilia.high m y
  let T := Tilia.turn m p y
  form (96*V+T) V (v.d.val y) (view (endp m p) y) (96*T) (v.h.val y)

def hiCode (m : ℕ) (p : Bool) :=
  let v := (Tilia.data m p).top
  let T := turn m p
  formula (add (upper m) T) (pair (Tilia.top m)) (pair v.d)
    (first (endp m p)) (mul T 96) (pair v.h)

theorem hi_ok (m : ℕ) (p : Bool) : Represents (hiCode m p) (2^515) (hi m p) := by
  have ht := int_ok (turn_ok m p) 96
  rw [Int.cast_ofNat] at ht
  exact formula_ok (add_ok (upper_ok m) (turn_ok m p)) (pair_ok (Tilia.top m))
    (pair_ok _) (first_ok _) ht (pair_ok _)

def lo (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Tilia.data m p
  let V := Tilia.low m y
  let T := Tilia.turn m p y
  form (V+2*T) V (v.left.d.val y-v.right.d.val y) (delta m p y)
    (4*T) (v.left.h.val y-v.right.h.val y)

def loCode (m : ℕ) (p : Bool) :=
  let v := Tilia.data m p
  let V := pair (Tilia.half m)
  let T := turn m p
  formula (add V (mul T 2)) V (sub (pair v.left.d) (pair v.right.d))
    (deltaCode m p) (mul T 4) (sub (pair v.left.h) (pair v.right.h))

theorem lo_ok (m : ℕ) (p : Bool) : Represents (loCode m p) (2^515) (lo m p) := by
  have ht := int_ok (turn_ok m p) 2
  have hu := int_ok (turn_ok m p) 4
  rw [Int.cast_ofNat] at ht hu
  exact formula_ok (add_ok (pair_ok (Tilia.half m)) ht) (pair_ok (Tilia.half m))
    (sub_ok (pair_ok _) (pair_ok _)) (deltaCode_ok m p) hu (sub_ok (pair_ok _) (pair_ok _))

end
end VortexM2.Camellia
