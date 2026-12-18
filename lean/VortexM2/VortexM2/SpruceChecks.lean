import VortexM2.SpruceData

open Filter Set
namespace VortexM2.Spruce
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

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c20 : check 2 false data20 = true := by decide +kernel
theorem c21 : check 2 true data21 = true := by decide +kernel
theorem c30 : check 3 false data30 = true := by decide +kernel
theorem c31 : check 3 true data31 = true := by decide +kernel

def data (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then data21 else data20) else (if p then data31 else data30)

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) : check m p (data m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact c20
  · exact c21
  · exact c30
  exact c31

end
end VortexM2.Spruce
