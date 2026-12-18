import VortexM2.BuxusAxis

open Filter Set
namespace VortexM2.Buxus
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

open Myrica (site column)
open Calyx (value image check)

def input (m j : ℕ) := if m = 2 then input2 j else input3 j
def v (m j : ℕ) (z : ℝ) : ℂ := ⟨image (input m j).r z,image (input m j).i z⟩
def eAt (m j : ℕ) (z : ℝ) : ℝ := image (input m j).e z
def rowR (m j : ℕ) :=
  if j = 5 then Petal.entries (Petal.re m 6) else Myrica.row (column m).r
def rowI (m j : ℕ) :=
  if j = 5 then Petal.entries (Petal.im m 6) else Myrica.row (column m).i
def digits (j : ℕ) := if j = 5 then 120 else 110

def test (a b : ℤ) (p : Poly) (l w : ℕ) :=
  decide (Density.mass p ≤ 32*2^l) && check a b p l w
def valid (m j : ℕ) :=
  let c := chart j
  let u := input m j
  test c.a c.b (Myrica.row (column m).e) 110 u.e &&
  test c.c c.d (rowR m j) (digits j) u.r &&
  test c.c c.d (rowI m j) (digits j) u.i

theorem aligned {a b : ℤ} {w l : ℕ} (hc : test a b A l w = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (ha : Aligned a b x y) :
    |value A l x-image w y| ≤ 1/2^81 := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact Calyx.replace_arg hc.2 hc.1 hx hy ha.1 ha.2

end
end VortexM2.Buxus
