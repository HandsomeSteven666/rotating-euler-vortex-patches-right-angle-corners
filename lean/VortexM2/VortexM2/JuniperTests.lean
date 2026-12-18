import VortexM2.JuniperData

open Filter Set
namespace VortexM2.Juniper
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

def height (m : ℕ) := Petal.entries (if m = 2 then height2 else height3)
def gradient (m : ℕ) := Petal.entries (if m = 2 then gradient2 else gradient3)

def center : ℤ := (33*2^110+(Calyx.l2:ℤ))/16
def radiusY : ℤ := 34*2^106
def half : ℤ := 2^111

def left (m : ℕ) :=
  check (-half) half (height m) (Petal.entries (Petal.re m 9)) 120 (-1) &&
  check (-half) half (gradient m) (lift (Birch.word m 9)) 120 1 &&
  Block.test field 153 (2^32) (Block.plus field (Petal.code (Petal.im m 9))
    (Bud.scalar (2^121)))

def right (m : ℕ) :=
  check center radiusY (height m) (Aspen.height m) 200 1 &&
  check center radiusY (gradient m) (Aspen.gradient m) 200 1 &&
  decide (Density.mass (height m) ≤ 32*2^120) &&
  decide (Density.mass (gradient m) ≤ 32*2^120)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem left₂ : left 2 = true := by decide +kernel
theorem left₃ : left 3 = true := by decide +kernel
theorem right₂ : right 2 = true := by decide +kernel
theorem right₃ : right 3 = true := by decide +kernel

theorem verified (hm : m ∈ Icc 2 3) : left m = true ∧ right m = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl
  · exact ⟨left₂,right₂⟩
  exact ⟨left₃,right₃⟩

end
end VortexM2.Juniper
