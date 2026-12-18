import VortexM2.TiliaRatio
import VortexM2.CypressCheck

open Filter Set
namespace VortexM2.Platanus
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
open Ilex (add add_ok int_ok repack number number_ok Step residual tail series extend)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Cypress (code code_ok pair pair_ok)
open Ilex (origin origin_ok target target_ok)

def turn (m : ℕ) (p : Bool) : Pair :=
  ⟨(code (Tilia.here m).r).scale (-1),
    (code (Tilia.here m).i).scale (if p then -1 else 1)⟩
def base (m : ℕ) := sub (pair (Tilia.half m)) origin
def side (m : ℕ) (p : Bool) :=
  sub (add (pair (Tilia.half m)) (mul (turn m p) 2)) (target p)
def upper (m : ℕ) := mul (pair (Tilia.top m)) 96

theorem turn_ok (m : ℕ) (p : Bool) : Represents (turn m p) (2^103) (Tilia.turn m p) := by
  constructor
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [Tilia.turn,Spruce.Pair.val,Maple.pick]
  · apply ((code_ok _).scale _).congr
    intro y
    cases p <;> norm_num [Tilia.turn,Spruce.Pair.val,Maple.pick]

theorem base_ok (m : ℕ) : Represents (base m) (2^103) (fun y =>
    Tilia.low m y-2*Fir.origin) := sub_ok (pair_ok _) origin_ok

theorem side_ok (m : ℕ) (p : Bool) : Represents (side m p) (2^103) (fun y =>
    Tilia.low m y+2*Tilia.turn m p y-2*Fir.target p) := by
  have h := int_ok (turn_ok m p) 2
  rw [Int.cast_ofNat] at h
  exact sub_ok (add_ok (pair_ok _) h) (target_ok p)

theorem upper_ok (m : ℕ) :
    Represents (upper m) (2^103) (fun y => 96*Tilia.high m y) := by
  have h := int_ok (pair_ok (Tilia.top m)) 96
  rw [Int.cast_ofNat] at h
  exact h

end
end VortexM2.Platanus
