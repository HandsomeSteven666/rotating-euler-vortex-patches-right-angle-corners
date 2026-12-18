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

theorem c3_4_0 : check 3 4 0 11 = true := by decide +kernel
theorem c3_4_1 : check 3 4 11 10 = true := by decide +kernel
theorem c3_4_2 : check 3 4 21 10 = true := by decide +kernel
theorem j3_4 : joint 3 4 = true := by decide +kernel

theorem c3_5_0 : check 3 5 0 11 = true := by decide +kernel
theorem c3_5_1 : check 3 5 11 10 = true := by decide +kernel
theorem c3_5_2 : check 3 5 21 10 = true := by decide +kernel
theorem j3_5 : joint 3 5 = true := by decide +kernel

theorem c3_6_0 : check 3 6 0 11 = true := by decide +kernel
theorem c3_6_1 : check 3 6 11 10 = true := by decide +kernel
theorem c3_6_2 : check 3 6 21 10 = true := by decide +kernel

end
end VortexM2.Genista
