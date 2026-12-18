import VortexM2.GenistaData2
import VortexM2.GenistaData3

open Filter Set
namespace VortexM2.Genista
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
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Wisteria (Band scaled mix orient moments)
open Laburnum (liftP rateP atX rate)
open Sorbus (time)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}


def data (m : ℕ) : List (List Vector) :=
  if m = 2 then [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6]
  else [p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6]
def entry (m i j : ℕ) : Vector := ((data m).getD i []).getD j ⟨0,0⟩
def line (w i n : ℕ) :=
  Block.plus field ((Petal.code w).scale (16*(1-(n:ℤ)))) ((Petal.rate w i).scale (-1))

def code (m i : ℕ) : ℕ → Pair
  | 0 => if m = 2 then Laburnum.bCode m i 0 else mul (Laburnum.bCode m i 0) (-1)
  | n+1 =>
    let v := entry m i n
    ⟨line v.r i (n+1),line v.i i (n+1)⟩

def task (m i n : ℕ) :=
  sub (mul ((Petal.val m i).times (code m i (n+1))) 2) (mul (code m i n) (2^121))
def check (m i l k : ℕ) :=
  (List.range k).all fun n => bounded (task m i (n+l)) 305 (2^142)
def joint (m i : ℕ) := (List.range 31).all fun n =>
  Laburnum.joint (entry m i n) (entry m (i+1) n)

end
end VortexM2.Genista
