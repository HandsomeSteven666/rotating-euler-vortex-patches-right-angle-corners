import VortexM2.IlexCheck

open Filter Set
namespace VortexM2.Ilex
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
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def slope (w : ℕ) : Pair := ⟨(code w).scale (-1),scalar (-(2^103))⟩
def turn (m : ℕ) (p : Bool) : Pair :=
  ⟨code (Yew.here m),scalar (if p then 2^103 else -(2^103))⟩

def origin := number (-(2^103)) (-(2^103))
def target (p : Bool) := number (2^103) (if p then 2^103 else -3*2^103)
def base (m : ℕ) := sub (slope (Yew.half m)) origin
def side (m : ℕ) (p : Bool) := sub (add (slope (Yew.half m)) (mul (turn m p) 2)) (target p)
def upper (m : ℕ) := mul (slope (Yew.top m)) 96

theorem slope_ok (w : ℕ) : Represents (slope w) (2^103) (Yew.vec w) := by
  constructor
  · apply ((code_ok _).scale _).congr
    intro y
    norm_num [Yew.vec,Aspen.linear]
  · apply (scalar_ok field _).congr
    intro y
    norm_num [Yew.vec,Aspen.linear]

theorem turn_ok (m : ℕ) (p : Bool) : Represents (turn m p) (2^103) (Yew.turn m p) := by
  constructor
  · apply (code_ok _).congr
    intro y
    cases p <;> norm_num [Yew.turn,Yew.vec,Aspen.linear,Maple.pick]
  · apply (scalar_ok field _).congr
    intro y
    cases p <;> norm_num [Yew.turn,Yew.vec,Aspen.linear,Maple.pick]

theorem origin_ok : Represents origin (2^103) (fun _ => 2*Fir.origin) := by
  apply number_ok <;> norm_num [Fir.origin,Aspen.linear,Complex.div_ofNat_im,Complex.div_ofNat_re]

theorem target_ok (p : Bool) : Represents (target p) (2^103) (fun _ => 2*Fir.target p) := by
  apply number_ok <;> cases p <;> norm_num [Fir.target,Maple.pick,Fir.origin,Aspen.linear,
    Complex.div_ofNat_im,Complex.div_ofNat_re]

theorem base_ok (m : ℕ) : Represents (base m) (2^103) (fun y =>
    Yew.low m y-2*Fir.origin) := sub_ok (slope_ok _) origin_ok

theorem side_ok (m : ℕ) (p : Bool) : Represents (side m p) (2^103) (fun y =>
    Yew.low m y+2*Yew.turn m p y-2*Fir.target p) := by
  have h := int_ok (turn_ok m p) 2
  rw [Int.cast_ofNat] at h
  exact sub_ok (add_ok (slope_ok _) h) (target_ok p)

theorem upper_ok (m : ℕ) :
    Represents (upper m) (2^103) (fun y => 96*Yew.high m y) := by
  have h := int_ok (slope_ok (Yew.top m)) 96
  rw [Int.cast_ofNat] at h
  exact h

def two := number (2^104) 0
def negI := number 0 (-(2^103))
theorem two_ok : Represents two (2^103) (fun _ => 2) := by apply number_ok <;> norm_num
theorem negI_ok : Represents negI (2^103) (fun _ => -I) := by apply number_ok <;> norm_num

end
end VortexM2.Ilex
