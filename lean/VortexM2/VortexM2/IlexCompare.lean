import VortexM2.IlexForm

open Filter Set
namespace VortexM2.Ilex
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
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def output (m : ℕ) (y : ℝ) :=
  (hi m false y+hi m true y).re+(lo m false y/8+lo m true y/8).re

def total (m : ℕ) :=
  add (mul (add (hiCode m false) (hiCode m true)) 8)
    (add (loCode m false) (loCode m true))

def goal (m : ℕ) := Frond.cheb field 63 (Graded.codes m 9)

def diff (m : ℕ) :=
  Block.plus field (total m).re ((goal m).scale (-(2^433)))

def accept (m : ℕ) := Block.test field 321 (2^462) (diff m)

theorem goal_ok (m : ℕ) : Exact field (goal m) (fun x => 2^85*table m 9 x) := by
  have h : (Graded.codes m 9).length ≤ 63+1 := Frond.length _ _
  apply (Frond.exact_cheb field h).congr
  intro y
  rw [Calyx.table_eq,Calyx.value]
  ring

theorem diff_ok (m : ℕ) :
    Exact field (diff m) (fun y => 2^518*(output m y-table m 9 y)) := by
  have h := int_ok (add_ok (hi_ok m false) (hi_ok m true)) 8
  have hh := add_ok h (add_ok (lo_ok m false) (lo_ok m true))
  apply (hh.re.plus ((goal_ok m).scale _)).congr
  intro y
  norm_num [output,Complex.div_ofNat_re]
  ring

set_option exponentiation.threshold 4096 in
theorem compare (hc : accept m = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |output m y-table m 9 y| ≤ 1/10^14 := by
  have h := (diff_ok m).bound hc hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^518)] at h
  push_cast at h
  linarith only [h]

end
end VortexM2.Ilex
