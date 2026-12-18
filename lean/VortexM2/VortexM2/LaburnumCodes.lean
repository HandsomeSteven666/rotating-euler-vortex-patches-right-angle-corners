import VortexM2.LaburnumData2
import VortexM2.LaburnumData3

open Filter Set
namespace VortexM2.Laburnum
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

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

def data (m : ℕ) : List (List Vector) :=
  if m = 2 then [p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6,p2_7,p2_8]
  else [p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6,p3_7,p3_8]
def entry (m i j : ℕ) : Vector := ((data m).getD i []).getD j ⟨0,0⟩
def tableAt (m i n : ℕ) := entry m i (n+1)
def axis (m i : ℕ) : Pair :=
  let v := entry m i 0
  ⟨Petal.code v.r,Petal.code v.i⟩

def difference (m i : ℕ) :=
  sub (Petal.realMul (Stem.code (Stem.coeff i)) (Petal.val m i))
    (mul (sub (axis m i) unit) (m*2^121))

def line (w i : ℕ) :=
  Block.plus field ((Petal.code w).scale 16) ((Petal.rate w i).scale (-1))
def bCode (m i n : ℕ) : Pair :=
  let v := tableAt m i n
  ⟨line v.r i,line v.i i⟩
def small (z : Pair) := bounded z 305 (2^142)
def large (z : Pair) := bounded z 457 (2^263)

def step (m : ℕ) (q : Pair) (v : ℕ → Pair) (n : ℕ) :=
  if m = 2 then small (twoCode q v n) else large (threeCode q v n)

def check (m i : ℕ) :=
  let q := axis m i
  let v := bCode m i
  bounded (difference m i) 281 (2^150) && small (startCode m q v) && (List.range 16).all (step m q v)

def joint (u v : Vector) :=
  decide (Petal.finish u.r = Petal.first v.r) && decide (Petal.finish u.i = Petal.first v.i)

def joined (m i : ℕ) := (List.range 17).all fun n => joint (tableAt m i n) (tableAt m (i+1) n)

end
end VortexM2.Laburnum
