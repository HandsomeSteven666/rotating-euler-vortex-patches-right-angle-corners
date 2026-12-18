import VortexM2.LindenData

open Filter Set
namespace VortexM2.Linden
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

theorem a20 : check 2 0 c20 = true := by decide +kernel
theorem a21 : check 2 1 c21 = true := by decide +kernel
theorem a22 : check 2 2 c22 = true := by decide +kernel
theorem a23 : check 2 3 c23 = true := by decide +kernel
theorem a24 : check 2 4 c24 = true := by decide +kernel
theorem a25 : check 2 5 c25 = true := by decide +kernel
theorem a26 : check 2 6 c26 = true := by decide +kernel
theorem a27 : check 2 7 c27 = true := by decide +kernel
theorem a30 : check 3 0 c30 = true := by decide +kernel
theorem a31 : check 3 1 c31 = true := by decide +kernel
theorem a32 : check 3 2 c32 = true := by decide +kernel
theorem a33 : check 3 3 c33 = true := by decide +kernel
theorem a34 : check 3 4 c34 = true := by decide +kernel
theorem a35 : check 3 5 c35 = true := by decide +kernel
theorem a36 : check 3 6 c36 = true := by decide +kernel
theorem a37 : check 3 7 c37 = true := by decide +kernel

def order2 : ℕ → Plan
  | 0 => c20
  | 1 => c21
  | 2 => c22
  | 3 => c23
  | 4 => c24
  | 5 => c25
  | 6 => c26
  | _ => c27

def order3 : ℕ → Plan
  | 0 => c30
  | 1 => c31
  | 2 => c32
  | 3 => c33
  | 4 => c34
  | 5 => c35
  | 6 => c36
  | _ => c37

def plan (m j : ℕ) := if m = 2 then order2 j else order3 j

theorem verified (hm : m ∈ Icc 2 3) (hj : j < 8) : check m j (plan m j) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  exact a37


def approx (m j : ℕ) (x y : ℝ) := state (Cassis.panel m j) (plan m j) x y

theorem models (hm : m ∈ Icc 2 3) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Cassis.Near (Cassis.ideal m (Cassis.time (Laurel.band j) x y)) (approx m j x y) :=
  good hm hj (verified hm hj) hx hy

end
end VortexM2.Linden
