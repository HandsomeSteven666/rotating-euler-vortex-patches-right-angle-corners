import VortexM2.CamelliaAdj
import VortexM2.CamelliaEstimate

open Filter Set
namespace VortexM2.Camellia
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
open Cypress (code code_ok pair pair_ok first first_ok view)
open Platanus (turn turn_ok upper upper_ok endp delta delta_ok deltaCode deltaCode_ok finalLog)

set_option exponentiation.threshold 4096

def finalHi (m : ℕ) (p : Bool) (y : ℝ) := factor m 96 y*hi m p y
def finalLo (m : ℕ) (p : Bool) (y : ℝ) := factor m (1/2) y*lo m p y
def finalHiCode (m : ℕ) (p : Bool) := (rotation m 192).times (hiCode m p)
def finalLoCode (m : ℕ) (p : Bool) := (rotation m 1).times (loCode m p)

theorem high_ok (m : ℕ) (p : Bool) :
    Represents (finalHiCode m p) (6*2^848) (finalHi m p) := by
  rw [show 6*(2:ℝ)^848 = 6*2^333*2^515 by norm_num]
  exact (rotation_ok (by norm_num : ((192:ℤ):ℝ) = 2*96) m).times (hi_ok m p)

theorem low_ok (m : ℕ) (p : Bool) :
    Represents (finalLoCode m p) (6*2^848) (finalLo m p) := by
  rw [show 6*(2:ℝ)^848 = 6*2^333*2^515 by norm_num]
  exact (rotation_ok (by norm_num : ((1:ℤ):ℝ) = 2*(1/2)) m).times (lo_ok m p)

def output (m : ℕ) (y : ℝ) :=
  (finalHi m false y+finalHi m true y).re+(finalLo m false y/8+finalLo m true y/8).re

def total (m : ℕ) :=
  add (mul (add (finalHiCode m false) (finalHiCode m true)) 8)
    (add (finalLoCode m false) (finalLoCode m true))

def goal (m : ℕ) := Frond.cheb field 63 (Graded.codes m 7)

def lowCoeffs (m : ℕ) : Poly :=
  if m = 2 then [4785,-9342,8692,-7710,6521,-5262,4053,-2982,2097,-1411,909,-561] else []

def shortCode (m : ℕ) := Frond.cheb field 11 (lowCoeffs m)
def shortValue (m : ℕ) (y : ℝ) := (terms 0 (lowCoeffs m)).eval y/2^64

def diff (m : ℕ) :=
  let raw := Block.plus field ((total m).re.scale 6) ((adjCode m).scale (2^207))
  let tgt := Block.plus field ((goal m).scale (-(36*2^766)))
    ((shortCode m).scale (-(36*2^786)))
  Block.plus field raw tgt

def accept (m : ℕ) := Block.test field 657 (2^802) (diff m)

theorem short_ok (m : ℕ) :
    Exact field (shortCode m) (fun y => 2^65*shortValue m y) := by
  have h : (lowCoeffs m).length ≤ 11+1 := by unfold lowCoeffs;split <;> decide
  apply (Frond.exact_cheb field h).congr
  intro y
  unfold shortValue
  ring

theorem short_bound (m : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |shortValue m y| ≤ 3/10^15 := by
  have h : Density.mass (lowCoeffs m) ≤ 54325 := by unfold lowCoeffs;split <;> decide
  have hv := (Hemlock.sum_bound hy (lowCoeffs m) 0).trans
    (show ↑(Density.mass (lowCoeffs m)) ≤ (54325:ℝ) by exact_mod_cast h)
  rw [shortValue,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^64)]
  exact (div_le_div_of_nonneg_right hv (by norm_num)).trans (by norm_num)

theorem goal_ok (m : ℕ) : Exact field (goal m) (fun x => 2^85*table m 7 x) := by
  have h : (Graded.codes m 7).length ≤ 63+1 := Frond.length _ _
  apply (Frond.exact_cheb field h).congr
  intro y
  rw [Calyx.table_eq,Calyx.value]
  ring

theorem diff_ok (m : ℕ) :
    Exact field (diff m) (fun y => 36*2^851*(output m y+adj m y-table m 7 y-shortValue m y)) := by
  have h := int_ok (add_ok (high_ok m false) (high_ok m true)) 8
  have hh := add_ok h (add_ok (low_ok m false) (low_ok m true))
  have hr := (hh.re.scale 6).plus ((adjCode_ok m).scale (2^207))
  apply (hr.plus (((goal_ok m).scale _).plus ((short_ok m).scale _))).congr
  intro y
  norm_num [output,Complex.div_ofNat_re]
  ring

set_option exponentiation.threshold 4096 in
theorem compare (hc : accept m = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |output m y+adj m y-table m 7 y| ≤ 36/10^15 := by
  have h := (diff_ok m).bound hc hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36*2^851)] at h
  push_cast at h
  have hl : |output m y+adj m y-table m 7 y-shortValue m y| ≤ 33/10^15 := by
    linarith only [h]
  rw [abs_le] at hl ⊢
  have hs := abs_le.mp (short_bound m hy)
  constructor <;> linarith only [hl.1,hl.2,hs.1,hs.2]

end
end VortexM2.Camellia
