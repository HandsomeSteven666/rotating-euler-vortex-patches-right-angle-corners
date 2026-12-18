import VortexM2.CassisData

open Filter Set
namespace VortexM2.Cassis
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

open Calyx (scan bit value)
open Holly (arg width scale transform trans_ok)
open Petal (entries)
variable {l₀ c₀ r₀ a₀ b₀ : ℤ} {P₀ : Poly}

def data (m : ℕ) := if m = 2 then data2 else data3

def test (m i : ℕ) :=
  let q := data m
  fits i q.e (lift (Stem.coeff i)) m &&
  fits i q.v.r (entries (Petal.re m i)) 1 &&
  fits i q.v.i (entries (Petal.im m i)) 1 &&
  fits i q.s (lift (Birch.word m i)) 1

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c26 : test 2 6 = true := by decide +kernel
theorem c27 : test 2 7 = true := by decide +kernel
theorem c28 : test 2 8 = true := by decide +kernel
theorem c29 : test 2 9 = true := by decide +kernel
theorem c36 : test 3 6 = true := by decide +kernel
theorem c37 : test 3 7 = true := by decide +kernel
theorem c38 : test 3 8 = true := by decide +kernel
theorem c39 : test 3 9 = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) (hi : i ∈ Icc 6 9) : test m i = true := by
  obtain ⟨_,_⟩ := hm
  obtain ⟨_,_⟩ := hi
  interval_cases m <;> interval_cases i
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c36
  · exact c37
  · exact c38
  exact c39

end
end VortexM2.Cassis
