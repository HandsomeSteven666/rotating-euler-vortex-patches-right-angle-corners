import VortexM2.CornusData
import VortexM2.PrunusCodes

open Filter Set
namespace VortexM2.Cornus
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

open Myrica (theta column)
open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok realMul realMul_ok)
open Ilex (add add_ok number number_ok)
open Aralia (pair pair_ok)
open Prunus (conjCode conj_ok)

def unit (m : ℕ) (p : Bool) : Acacia.Pair :=
  if m = 2 then (if p then high2 else low2) else (if p then high3 else low3)
def factor (m : ℕ) (p : Bool) (y : ℝ) := (unit m p).val y
def val (m : ℕ) (p : Bool) := if p then Cytisus.roof m else Aster.half m
def angle (m : ℕ) := Frond.cheb field 49 (Myrica.row (column m).e)
def offset (p : Bool) : ℂ := if p then 1 else 2
def base (m : ℕ) (p : Bool) (y : ℝ) :=
  offset p+(theta m y:ℂ)*(val m p).val y
def baseCode (m : ℕ) (p : Bool) :=
  add (number (if p then 2^214 else 2^215) 0) (realMul (angle m) (pair (val m p)))
def test (m : ℕ) (p : Bool) :=
  let z := baseCode m p
  bounded (sub ((pair (unit m p)).times z) (mul (conjCode z) (2^103))) 389 (2^225)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) : test m p = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p <;> decide +kernel

theorem exact_angle (m : ℕ) :
    Exact field (angle m) (fun y => 2^111*theta m y) := by
  apply (Frond.exact_cheb field (D:=49) (Frond.length 50 (column m).e)).congr
  intro y
  unfold theta Myrica.atY Myrica.row Calyx.value
  ring

theorem exact_base (m : ℕ) (p : Bool) :
    Represents (baseCode m p) (2^214) (base m p) := by
  have hh := realMul_ok (exact_angle m) (pair_ok (val m p))
  rw [show (2:ℝ)^111*2^103 = 2^214 by norm_num] at hh
  have he : Represents (number (if p then 2^214 else 2^215) 0) (2^214) (fun _ => offset p) := by
    apply number_ok <;> cases p <;> norm_num [offset]
  exact add_ok he hh

theorem residual (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖factor m p y*base m p y-conj (base m p y)‖ ≤ 1/2^80 := by
  have ha := exact_base m p
  have hb := mul_ok (conj_ok ha) (2^103)
  rw [Int.cast_pow,Int.cast_ofNat] at hb
  have hc := Petal.packed (sub_ok ((pair_ok (unit m p)).times ha) hb)
    (by positivity) (passed hm p) hy
  unfold factor
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at hc
  linarith only [hc]

end
end VortexM2.Cornus
