import VortexM2.SalixData

open Filter Set
namespace VortexM2.Salix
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

def data (m : ℕ) := if m = 2 then data2 else data3

def test (m i : ℕ) :=
  let q := data m
  fits i q.e (lift (Stem.coeff i)) m &&
  fits i q.v.r (Petal.entries (Petal.re m i)) 1 &&
  fits i q.v.i (Petal.entries (Petal.im m i)) 1 &&
  fits i q.s (lift (Birch.word m i)) 1

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c25 : test 2 5 = true := by decide +kernel
theorem c26 : test 2 6 = true := by decide +kernel
theorem c27 : test 2 7 = true := by decide +kernel
theorem c35 : test 3 5 = true := by decide +kernel
theorem c36 : test 3 6 = true := by decide +kernel
theorem c37 : test 3 7 = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) (hi : i ∈ Icc 5 7) : test m i = true := by
  obtain ⟨_,_⟩ := hm
  obtain ⟨_,_⟩ := hi
  interval_cases m <;> interval_cases i
  · exact c25
  · exact c26
  · exact c27
  · exact c35
  · exact c36
  exact c37

end
end VortexM2.Salix
