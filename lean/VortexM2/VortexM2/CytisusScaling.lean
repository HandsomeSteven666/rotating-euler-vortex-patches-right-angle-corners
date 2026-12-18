import VortexM2.CytisusWide
import VortexM2.AraliaCheck
import VortexM2.RowanFace

open Filter Set
namespace VortexM2.Cytisus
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

open Rowan (anchor pivot)
open Aralia (code code_ok)
open Acacia (atY Pair)
open Aster (topX top here)

def wide (m : ℕ) := if m = 2 then wide2 else wide3
def roof (m : ℕ) := if m = 2 then upper2 else upper3
def fit (v w : ℕ) :=
  Block.test field 145 (2^124)
    (Block.plus field ((code v).scale pivot) ((code w).scale (-(2^120))))

def validPair (v w : Pair) := fit v.r w.r && fit v.i w.i

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem fitted (hm : m ∈ Icc 2 3) :
    validPair (here m) (wide m) = true ∧ validPair (top m) (roof m) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases he with rfl|rfl <;> decide +kernel

theorem approx_real {v w : ℕ} (hc : fit v w = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |anchor*atY v y-atY w y| ≤ 1/2^90 := by
  have hh := (((code_ok v).scale pivot).plus ((code_ok w).scale (-(2^120)))).bound hc hy
  push_cast at hh
  rw [abs_le] at hh
  rw [abs_le,anchor]
  constructor <;> linarith only [hh.1,hh.2]

theorem approx_pair {v w : Pair} (hc : validPair v w = true) (hy : y ∈ Icc (-1:ℝ) 1)
    (hv : ‖v.val y‖ ≤ 3) : ‖(topX:ℂ)*v.val y-w.val y‖ ≤ 1/2^88 := by
  rw [validPair,Bool.and_eq_true] at hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((anchor:ℂ)*v.val y) _).trans ?_
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  refine (add_le_add (mul_le_mul Rowan.anchor_close hv (norm_nonneg _) (by norm_num))
    (Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact (add_le_add le_rfl (add_le_add (approx_real hc.1 hy) (approx_real hc.2 hy))).trans
    (by norm_num)

end
end VortexM2.Cytisus
