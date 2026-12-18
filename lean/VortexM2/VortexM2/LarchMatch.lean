import VortexM2.LarchFaces
import VortexM2.LarchModels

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

theorem aligned200 : aligned true tile200 Hazel.tile20 = true := by decide +kernel
theorem aligned201 : aligned true tile201 Hazel.tile21 = true := by decide +kernel
theorem aligned210 : aligned false tile210 Hazel.tile20 = true := by decide +kernel
theorem aligned211 : aligned false tile211 Hazel.tile21 = true := by decide +kernel
theorem aligned300 : aligned true tile300 Hazel.tile30 = true := by decide +kernel
theorem aligned301 : aligned true tile301 Hazel.tile31 = true := by decide +kernel
theorem aligned310 : aligned false tile310 Hazel.tile30 = true := by decide +kernel
theorem aligned311 : aligned false tile311 Hazel.tile31 = true := by decide +kernel

theorem matches_ends (hm : m ∈ Icc 2 3) (b p : Bool) :
    aligned (!b) (data m b p) (Hazel.data m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases b <;> cases p
  · exact aligned200
  · exact aligned201
  · exact aligned210
  · exact aligned211
  · exact aligned300
  · exact aligned301
  · exact aligned310
  · exact aligned311

end
end VortexM2.Larch
