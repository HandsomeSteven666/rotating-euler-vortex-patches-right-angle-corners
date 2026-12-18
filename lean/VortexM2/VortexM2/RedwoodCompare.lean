import VortexM2.RedwoodRotate

open Filter Set
namespace VortexM2.Redwood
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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)
open Cypress (code code_ok pair pair_ok turn turn_ok upper upper_ok first first_ok view endp
  delta delta_ok deltaCode deltaCode_ok finalLog)

def finalHi (m : ℕ) (p : Bool) (y : ℝ) := factor m 96 y*hi m p y
def finalLo (m : ℕ) (p : Bool) (y : ℝ) := factor m (1/2) y*lo m p y
def finalHiCode (m : ℕ) (p : Bool) := (rotation m 192).times (hiCode m p)
def finalLoCode (m : ℕ) (p : Bool) := (rotation m 1).times (loCode m p)

theorem high_ok (m : ℕ) (p : Bool) :
    Represents (finalHiCode m p) (2^626) (finalHi m p) := by
  rw [show (2:ℝ)^626 = 2^111*2^515 by norm_num]
  exact (rotation_ok (by norm_num : ((192:ℤ):ℝ) = 2*96) m).times (hi_ok m p)

theorem low_ok (m : ℕ) (p : Bool) :
    Represents (finalLoCode m p) (2^626) (finalLo m p) := by
  rw [show (2:ℝ)^626 = 2^111*2^515 by norm_num]
  exact (rotation_ok (by norm_num : ((1:ℤ):ℝ) = 2*(1/2)) m).times (lo_ok m p)

def output (m : ℕ) (y : ℝ) :=
  (finalHi m false y+finalHi m true y).re+(finalLo m false y/8+finalLo m true y/8).re

def total (m : ℕ) :=
  add (mul (add (finalHiCode m false) (finalHiCode m true)) 8)
    (add (finalLoCode m false) (finalLoCode m true))

def goal (m : ℕ) := Frond.cheb field 63 (Graded.codes m 8)

def diff (m : ℕ) :=
  Block.plus field (total m).re ((goal m).scale (-(2^544)))

def accept (m : ℕ) := Block.test field 505 (2^574) (diff m)

theorem goal_ok (m : ℕ) : Exact field (goal m) (fun x => 2^85*table m 8 x) := by
  have h : (Graded.codes m 8).length ≤ 63+1 := Frond.length _ _
  apply (Frond.exact_cheb field h).congr
  intro y
  rw [Calyx.table_eq,Calyx.value]
  ring

theorem diff_ok (m : ℕ) :
    Exact field (diff m) (fun y => 2^629*(output m y-table m 8 y)) := by
  have h := int_ok (add_ok (high_ok m false) (high_ok m true)) 8
  have hh := add_ok h (add_ok (low_ok m false) (low_ok m true))
  apply (hh.re.plus ((goal_ok m).scale _)).congr
  intro y
  norm_num [output,Complex.div_ofNat_re]
  ring

set_option exponentiation.threshold 4096 in
theorem compare (hc : accept m = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |output m y-table m 8 y| ≤ 15/10^15 := by
  have h := (diff_ok m).bound hc hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^629)] at h
  push_cast at h
  linarith only [h]

end
end VortexM2.Redwood
