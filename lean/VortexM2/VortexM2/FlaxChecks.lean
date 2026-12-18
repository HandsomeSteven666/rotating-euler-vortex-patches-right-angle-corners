import VortexM2.FlaxData

open Filter Set
namespace VortexM2.Flax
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

theorem h_ok20 : test band0 h20 (Juniper.height 2) = true := by decide +kernel
theorem g_ok20 : test band0 g20 (Juniper.gradient 2) = true := by decide +kernel
theorem h_ok21 : test band1 h21 (Juniper.height 2) = true := by decide +kernel
theorem g_ok21 : test band1 g21 (Juniper.gradient 2) = true := by decide +kernel
theorem h_ok22 : test band2 h22 (Juniper.height 2) = true := by decide +kernel
theorem g_ok22 : test band2 g22 (Juniper.gradient 2) = true := by decide +kernel
theorem h_ok23 : test band3 h23 (Juniper.height 2) = true := by decide +kernel
theorem g_ok23 : test band3 g23 (Juniper.gradient 2) = true := by decide +kernel
theorem h_ok30 : test band0 h30 (Juniper.height 3) = true := by decide +kernel
theorem g_ok30 : test band0 g30 (Juniper.gradient 3) = true := by decide +kernel
theorem h_ok31 : test band1 h31 (Juniper.height 3) = true := by decide +kernel
theorem g_ok31 : test band1 g31 (Juniper.gradient 3) = true := by decide +kernel
theorem h_ok32 : test band2 h32 (Juniper.height 3) = true := by decide +kernel
theorem g_ok32 : test band2 g32 (Juniper.gradient 3) = true := by decide +kernel
theorem h_ok33 : test band3 h33 (Juniper.height 3) = true := by decide +kernel
theorem g_ok33 : test band3 g33 (Juniper.gradient 3) = true := by decide +kernel

end
end VortexM2.Flax
