import VortexM2.LarchReduce

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Code Tile bits width input packed rate fixed twice)

def vec (m : ℕ) (b : Bool) : Code := ⟨input (realAt m b),input (imagAt m b)⟩
def slope (m : ℕ) (b : Bool) : Code :=
  ⟨input (g m b),Cedar.scalar (2^112)⟩

def growth (b : Bool) : Cedar.Block :=
  Cedar.horizontal (Frond.cheb bits 23 (Graded.unpack 24 (coeff b)))

def first (m : ℕ) (b p : Bool) (t : Tile) :=
  let V := vec m b
  let B := V.real (growth b)
  let A := B.plus ((fixed m p).scale (2^121))
  let S := (B.scale 2).plus A
  let L := (slope m b).times (packed t.d)
  let K := V.times (rate t.d)
  (twice.plus (S.times L)).plus ((A.times K).scale (-1))

def second (m : ℕ) (b p : Bool) (t : Tile) :=
  let B := (vec m b).real (growth b)
  let A := B.plus ((fixed m p).scale (2^121))
  let L := (slope m b).times (packed t.d)
  (twice.plus (A.times L)).plus (((packed t.h).plus (rate t.h)).scale (-(2^347)))

end
end VortexM2.Larch
