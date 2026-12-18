import VortexM2.HollyData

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

open Petal (entries)
def re (m : ℕ) := if m = 2 then real2 else real3
def im (m : ℕ) := if m = 2 then imag2 else imag3
def grad (m : ℕ) := if m = 2 then slope2 else slope3

def mid (i : ℕ) : ℤ := if i = 8 then -1024 else 512
def span (i : ℕ) : ℤ := if i = 8 then 512 else 1024

def fits (i : ℕ) (w : ℕ) (p : Poly) :=
  check (mid i) (span i) (entries w) p 120 1

def test (m i : ℕ) :=
  fits i (re m) (entries (Petal.re m i)) &&
  fits i (im m) (entries (Petal.im m i)) &&
  fits i (grad m) (lift (Birch.word m i))

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem f8 : fits 8 frequency (lift (Stem.coeff 8)) = true := by decide +kernel
theorem f9 : fits 9 frequency (lift (Stem.coeff 9)) = true := by decide +kernel
theorem t28 : test 2 8 = true := by decide +kernel
theorem t29 : test 2 9 = true := by decide +kernel
theorem t38 : test 3 8 = true := by decide +kernel
theorem t39 : test 3 9 = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) (hi : i ∈ Icc 8 9) :
    test m i = true ∧ fits i frequency (lift (Stem.coeff i)) = true := by
  obtain ⟨_,_⟩ := hm
  obtain ⟨_,_⟩ := hi
  interval_cases m <;> interval_cases i
  · exact ⟨t28,f8⟩
  · exact ⟨t29,f9⟩
  · exact ⟨t38,f8⟩
  exact ⟨t39,f9⟩

end
end VortexM2.Holly
