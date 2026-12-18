import VortexM2.RowanCode
import VortexM2.RowanInputs

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Code bits width Rep)
variable {hh : Input} {q₀ : Poly} {b₀ : Bool}

theorem input_ok (ht : test hh q₀ = true) :
    Cedar.Exact bits width (input hh) (fun x y => 2^112*hh.atPoint x y) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hv : hh.data.length ≤ 36+1 := by simpa [Input.data] using ht.1.1.1
  apply (Pine.grid_ok (by decide : 0 < bits) (shape_ok hh) hv false width).congr
  intro x y
  rw [Input.atPoint,Alder.value,Cedar.select,if_neg (by decide)]
  ring

theorem vec_ok (hm : m ∈ Icc 2 3) : Rep (vec m) 112 (vector m) :=
  ⟨input_ok (tests hm).2.1,input_ok (tests hm).2.2⟩

theorem factor_ok (hm : m ∈ Icc 2 3) : Rep (slope m) 112 (factor m) := by
  constructor
  · apply (input_ok (tests hm).1).congr
    intro x y
    simp [factor]
  apply (Cedar.scalar_ok bits width (2^112)).congr
  intro x y
  norm_num [factor]

theorem decay_ok : Cedar.Exact bits width decay
    (fun x _ => 2^121*inv x) := by
  apply (Cedar.along_x bits width (a:=28) (Frond.length 29 digits)).congr
  intro x y
  rw [short,inv,Stem.poly]
  ring

set_option exponentiation.threshold 2048 in
theorem sharp {z : Code} {f : ℝ → ℝ → ℂ}
    (hu : Rep z 449 (fun x y => 21*f x y)) (hc : check z = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ 1/2^68 := by
  rw [check,Bool.and_eq_true] at hc
  have hr := hu.re.bound hc.1 hx hy
  have hi := hu.im.bound hc.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^449)] at hr hi
  push_cast at hr hi
  have hh := Complex.norm_le_abs_re_add_abs_im (21*f x y)
  rw [norm_mul,show ‖(21:ℂ)‖ = 21 by norm_num] at hh
  linarith only [hr,hi,hh]

end
end VortexM2.Rowan
