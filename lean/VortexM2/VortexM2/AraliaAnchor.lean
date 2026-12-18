import VortexM2.AraliaSpeed

open Filter Set
namespace VortexM2.Aralia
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

open Acacia (Pair atY row)
open Tamarix (column theta)
open Sorbus (site)
variable {v : Pair} {l₀ : ℤ} {w u : ℕ}

def last (w : ℕ) := (Sap.ends (row w)).2
def headAngle (m : ℕ) := (Sap.ends (Tamarix.row (column m).e)).2
def anchor (m : ℕ) (l : ℤ) (v : Pair) :=
  let z := l*headAngle m
  decide (|6*last v.r*2^228-6*2^330+3*z^2*2^110| ≤ 2^253) &&
    decide (|6*last v.i*2^228-6*z*2^220+z^3| ≤ 2^253)
def validRot (m : ℕ) (l : ℤ) (v : Pair) :=
  checkRate m l v && anchor m l v &&
    decide (Density.mass (row v.r)+Density.mass (row v.i) ≤ 2^103)

def unit (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then quick2 else slow2) else (if p then quick3 else slow3)

def freq (p : Bool) : ℤ := if p then 192 else 1

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem rot_pass (hm : m ∈ Icc 2 3) (p : Bool) :
    validRot m (freq p) (unit m p) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> cases p <;> decide +kernel

theorem last_eq (w : ℕ) : atY w 1 = (last w:ℝ)/2^102 := by
  simp only [atY,row,Calyx.value,Sap.ends_right,Nat.cast_zero,Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one,one_mul,last]

theorem head_eq (m : ℕ) : theta m 1 = (headAngle m:ℝ)/2^110 := by
  simp only [theta,Tamarix.atY,Calyx.value,Sap.ends_right,Nat.cast_zero,Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one,one_mul,headAngle]

theorem norm_at (w : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atY w y| ≤ (Density.mass (row w):ℝ)/2^102 := by
  rw [atY,Calyx.value,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^102)]
  exact div_le_div_of_nonneg_right (Hemlock.sum_bound hy _ 0) (by norm_num)

theorem bounded_unit (hc : validRot m l₀ v = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖v.val y‖ ≤ 2 := by
  rw [validRot,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he : (Density.mass (row v.r):ℝ)+Density.mass (row v.i) ≤ 2^103 := by exact_mod_cast hc.2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (norm_at v.r hy) (norm_at v.i hy)).trans (by linarith only [he]))

def cubic (t : ℝ) : ℂ := ⟨1-t^2/2,t-t^3/6⟩

theorem anchor_ok (hc : anchor m l₀ v = true) :
    ‖v.val 1-cubic (l₀*theta m 1)‖ ≤ 1/2^78 := by
  simp only [anchor,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr : |6*(last v.r:ℝ)*2^228-6*2^330+3*((l₀:ℝ)*headAngle m)^2*2^110| ≤ 2^253 := by
    exact_mod_cast hc.1
  have hi : |6*(last v.i:ℝ)*2^228-6*((l₀:ℝ)*headAngle m)*2^220+((l₀:ℝ)*headAngle m)^3| ≤ 2^253 := by
    exact_mod_cast hc.2
  rw [abs_le] at hr hi
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,cubic,Pair.val,last_eq,head_eq]
  refine (add_le_add ?_ ?_).trans (by norm_num : (1:ℝ)/2^79+1/2^79 ≤ 1/2^78)
  · rw [abs_le]
    constructor <;> linarith only [hr.1,hr.2]
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2]

end
end VortexM2.Aralia
