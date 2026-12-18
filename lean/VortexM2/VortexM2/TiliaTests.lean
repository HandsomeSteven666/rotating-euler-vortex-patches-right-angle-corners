import VortexM2.TiliaVectors
import VortexM2.CatalpaEdges

open Filter Set
namespace VortexM2.Tilia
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

open Spruce (row atY Pair)
open Juniper (check)
def here (m : ℕ) := if m = 2 then here2 else here3
def half (m : ℕ) := if m = 2 then half2 else half3
def top (m : ℕ) := if m = 2 then top2 else top3

def base : ℤ := -17*2^107
def left : ℤ := base+(Calyx.l2:ℤ)/8
def right : ℤ := base-(Calyx.l96:ℤ)/8
def radY : ℤ := 10*2^107

def one (a : ℤ) (p w : ℕ) :=
  check a radY (Petal.entries p) (row w) 102 1 &&
  decide (Density.mass (Petal.entries p) ≤ 32*2^120)
def pair (m : ℕ) (a : ℤ) (p : Pair) :=
  one a ((Cassis.data m).v.r) p.r && one a ((Cassis.data m).v.i) p.i

def test (m : ℕ) :=
  pair m base (here m) && pair m left (half m) && pair m right (top m)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem t2 : test 2 = true := by decide +kernel
theorem t3 : test 3 = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) : test m = true := by
  have h : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases h with rfl|rfl
  · exact t2
  exact t3

end
end VortexM2.Tilia
