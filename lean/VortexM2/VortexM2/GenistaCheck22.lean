import VortexM2.GenistaCodes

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

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c2_2_0 : check 2 2 0 11 = true := by decide +kernel
theorem c2_2_1 : check 2 2 11 10 = true := by decide +kernel
theorem c2_2_2 : check 2 2 21 10 = true := by decide +kernel
theorem j2_2 : joint 2 2 = true := by decide +kernel

theorem c2_3_0 : check 2 3 0 11 = true := by decide +kernel
theorem c2_3_1 : check 2 3 11 10 = true := by decide +kernel
theorem c2_3_2 : check 2 3 21 10 = true := by decide +kernel
theorem j2_3 : joint 2 3 = true := by decide +kernel

end
end VortexM2.Genista
