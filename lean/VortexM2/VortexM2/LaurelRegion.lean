import VortexM2.LaurelShape

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
inductive Region
  | near | mid | far

def region (j : ℕ) := if j < 5 then Region.near else if j < 7 then .mid else .far

def Region.step : Region → ℝ
  | near => 1
  | mid => 8
  | far => 96

def Region.factor : Region → ℝ
  | near => 2
  | mid => 8
  | far => 1

def Region.size : Region → ℝ
  | near => 4
  | _ => 1

def Region.rate : Region → ℝ
  | near => 6
  | _ => 2

def Region.tol : Region → ℝ
  | near => 1/2^61
  | mid => 1/2^64
  | far => 1/2^67

structure Bound (q w : State) : Prop where
  e : Close q.e w.e (1/2^40) (1/2^76)
  v : Close q.v w.v 5 (1/2^75)
  u : Close q.u w.u 3 (1/2^76)
  g : Close q.g w.g 5 (1/2^73)
  sq : Close q.sq w.sq 7 (9/2^73)
  vg : Close q.vg w.vg 7 (9/2^73)
  vu : Close q.vu w.vu 3 (1/2^71)

structure Parameters (q w : State) (r : Region) (X X₀ Y Y₀ O O₀ T T₀ : ℂ) : Prop where
  field : Bound q w
  x : Close X X₀ r.factor (1/2^76)
  y : Close Y Y₀ 1 (1/2^76)
  angle : Close O O₀ (1/2^40) (1/2^76)
  t : Close T T₀ 3 (1/2^75)

end
end VortexM2.Laurel
