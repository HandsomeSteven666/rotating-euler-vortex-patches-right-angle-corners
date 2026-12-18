import VortexM2.LaurelData

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
def column (m : ℕ) := if m = 2 then col2 else col3
def row (w : ℕ) := Graded.unpack 42 w
def atY (w : ℕ) := Calyx.value (row w) 110
def base (m : ℕ) (y : ℝ) : ℂ := ⟨atY (column m).r y,atY (column m).i y⟩
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p (base m y)
def theta (m : ℕ) (y : ℝ) := atY (column m).e y

def test (a b : ℕ) := Holly.check (-704) 608 (Petal.entries a) (row b) 110 1

def check (m : ℕ) :=
  test (Holly.re m) (column m).r && test (Holly.im m) (column m).i &&
  test (Holly.data m).e.wide (column m).e

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c2 : check 2 = true := by decide +kernel
theorem c3 : check 3 = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) : check m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact c2
  exact c3

theorem checked {u₀ w₀ : ℕ} (ht : test u₀ w₀ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Holly.atTime u₀ (outer y)-atY w₀ y| ≤ 1/2^90 := by
  unfold test at ht
  have hh := Holly.sound ht hy
  rw [show Holly.arg (-704) 608 y = Holly.loc (outer y) by
    norm_num [Holly.arg,Holly.loc,outer];ring,Int.cast_one,one_mul] at hh
  exact hh

end
end VortexM2.Laurel
