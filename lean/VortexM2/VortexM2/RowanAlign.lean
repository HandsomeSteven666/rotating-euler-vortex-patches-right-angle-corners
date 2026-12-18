import VortexM2.RowanModels

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Tile Pair Rows)

def pivot := Stem.finish Larch.exp1
def anchor : ℝ := pivot/2^120

def residualAt (v u : Rows) :=
  Block.test field 65 (2^132)
    (Block.plus field ((Frond.cheb field 32 (Larch.face true v)).scale pivot)
      ((Frond.cheb field 32 (Larch.face false u)).scale (-(2^120))))

def secondAt (v u : Rows) :=
  Block.test field 65 (2^12)
    (Block.plus field ((Frond.cheb field 32 (Larch.face true v)).scale 4)
      ((Frond.cheb field 32 (Larch.face false u)).scale (-1)))

def joinTest (v u : Tile) := (residualAt v.d.r u.d.r && residualAt v.d.i u.d.i) &&
  (secondAt v.h.r u.h.r && secondAt v.h.i u.h.i)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem join20 : joinTest Larch.tile210 tile20 = true := by decide +kernel
theorem join21 : joinTest Larch.tile211 tile21 = true := by decide +kernel
theorem join30 : joinTest Larch.tile310 tile30 = true := by decide +kernel
theorem join31 : joinTest Larch.tile311 tile31 = true := by decide +kernel

theorem joined (hm : m ∈ Icc 2 3) (p : Bool) :
    joinTest (Larch.data m true p) (data m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact join20
  · exact join21
  · exact join30
  exact join31

end
end VortexM2.Rowan
