import VortexM2.BuxusTest

open Filter Set
namespace VortexM2.Buxus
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

theorem ok30 : valid 3 0 = true := by decide +kernel
theorem ok31 : valid 3 1 = true := by decide +kernel
theorem ok32 : valid 3 2 = true := by decide +kernel
theorem ok33 : valid 3 3 = true := by decide +kernel
theorem ok34 : valid 3 4 = true := by decide +kernel
theorem ok35 : valid 3 5 = true := by decide +kernel
theorem ok36 : valid 3 6 = true := by decide +kernel
theorem ok37 : valid 3 7 = true := by decide +kernel

end
end VortexM2.Buxus
