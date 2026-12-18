import VortexM2.CamelliaCompare

open Filter Set
namespace VortexM2.Camellia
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

theorem accept2 : accept 2 = true := by decide +kernel
theorem accept3 : accept 3 = true := by decide +kernel

theorem ready (hm : m ∈ Icc 2 3) : accept m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact accept2
  exact accept3

end
end VortexM2.Camellia
