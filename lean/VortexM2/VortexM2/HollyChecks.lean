import VortexM2.HollyProducts

open Filter Set
namespace VortexM2.Holly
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

theorem c2 : valid 2 f2 = true := by decide +kernel
theorem c3 : valid 3 f3 = true := by decide +kernel

def data (m : ℕ) := if m = 2 then f2 else f3

theorem verified (hm : m ∈ Icc 2 3) : valid m (data m) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact c2
  exact c3

end
end VortexM2.Holly
