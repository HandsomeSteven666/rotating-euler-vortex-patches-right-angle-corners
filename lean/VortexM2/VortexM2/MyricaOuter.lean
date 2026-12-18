import VortexM2.MyricaColumns

open Filter Set
namespace VortexM2.Myrica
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

open Tamarix (restricts restricts_ok pointX)
def outer (y : ℝ) := 27/4+9/4*y
theorem outer_mem (hy : y ∈ Icc (-1:ℝ) 1) : outer y ∈ Icc (5/2:ℝ) 9 := by
  rw [outer]
  constructor <;> linarith only [hy.1,hy.2]

def row (w : ℕ) := Graded.unpack 50 w
def atY (w : ℕ) := Calyx.value (row w) 110
def column (m : ℕ) := if m = 2 then col2 else col3
def base (m : ℕ) (y : ℝ) : ℂ := ⟨atY (column m).r y,atY (column m).i y⟩
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p (base m y)
def theta (m : ℕ) (y : ℝ) := atY (column m).e y

def slice (a b : ℕ) := restricts 32 288 0 512 (Salix.entries a) (row b) 1

def validAt (m : ℕ) :=
  slice ((data m).v.r) (column m).r && slice ((data m).v.i) (column m).i &&
  slice (data m).e (column m).e

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem t2 : validAt 2 = true := by decide +kernel
theorem t3 : validAt 3 = true := by decide +kernel

theorem aligned (hm : m ∈ Icc 2 3) : validAt m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact t2
  exact t3

theorem checked {u₀ w₀ : ℕ} (ht : slice u₀ w₀ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atTime u₀ (outer y)-atY w₀ y| ≤ 1/2^84 := by
  unfold slice at ht
  have hh := restricts_ok ht hy
  rw [show pointX 32 288 y = loc (outer y) by norm_num [pointX,loc,outer];ring,
    show pointX 0 512 y = y by norm_num [pointX],Int.cast_one,one_mul] at hh
  exact hh

end
end VortexM2.Myrica
