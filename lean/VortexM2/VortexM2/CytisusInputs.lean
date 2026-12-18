import VortexM2.CytisusRoof
import VortexM2.AraliaInputs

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

open Aralia (code code_ok pair pair_ok)
open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok repack number number_ok Step residual tail series extend)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Ilex (origin origin_ok target target_ok)

def turn (m : ℕ) (p : Bool) : Pair :=
  ⟨(code (Aster.here m).r).scale (-1),
    (code (Aster.here m).i).scale (if p then -1 else 1)⟩
def base (m : ℕ) := sub (pair (Aster.half m)) origin
def side (m : ℕ) (p : Bool) :=
  sub (add (pair (Aster.half m)) (mul (turn m p) 2)) (target p)
def upper (m : ℕ) := pair (roof m)

theorem turn_ok (m : ℕ) (p : Bool) : Represents (turn m p) (2^103) (Aster.turn m p) := by
  constructor
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [Aster.turn,Acacia.Pair.val,Maple.pick]
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [Aster.turn,Acacia.Pair.val,Maple.pick]

theorem base_ok (m : ℕ) : Represents (base m) (2^103) (fun y =>
    Aster.low m y-2*Fir.origin) := sub_ok (pair_ok _) origin_ok

theorem side_ok (m : ℕ) (p : Bool) : Represents (side m p) (2^103) (fun y =>
    Aster.low m y+2*Aster.turn m p y-2*Fir.target p) := by
  have h := int_ok (turn_ok m p) 2
  rw [Int.cast_ofNat] at h
  exact sub_ok (add_ok (pair_ok _) h) (target_ok p)

theorem upper_ok (m : ℕ) :
    Represents (upper m) (2^103) (roof m).val := pair_ok _

def largeTurn (m : ℕ) (p : Bool) : Pair :=
  ⟨(code (wide m).r).scale (-1),
    (code (wide m).i).scale (if p then -1 else 1)⟩

theorem largeTurn_ok (m : ℕ) (p : Bool) : Represents (largeTurn m p) (2^103) (longTurn m p) := by
  constructor
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [longTurn,Acacia.Pair.val,Maple.pick]
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [longTurn,Acacia.Pair.val,Maple.pick]

end
end VortexM2.Cytisus
