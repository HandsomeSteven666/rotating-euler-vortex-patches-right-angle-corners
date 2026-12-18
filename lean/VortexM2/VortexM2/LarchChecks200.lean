import VortexM2.LarchTiles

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
set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem ok200 : (Hazel.valid tile200.d && Hazel.valid tile200.h) = true := by decide +kernel
theorem a200r : Hazel.test (first 2 false false tile200).r = true := by decide +kernel
theorem a200i : Hazel.test (first 2 false false tile200).i = true := by decide +kernel
theorem b200r : Hazel.test (second 2 false false tile200).r = true := by decide +kernel
theorem b200i : Hazel.test (second 2 false false tile200).i = true := by decide +kernel

end
end VortexM2.Larch
