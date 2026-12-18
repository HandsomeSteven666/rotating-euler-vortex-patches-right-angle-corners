import VortexM2.LarchCode

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Code bits width Rep)
variable {hh : Alder.Input} {q₀ : Poly} {b₀ : Bool}

theorem input_ok (ht : test b₀ hh q₀ = true) :
    Cedar.Exact bits width (Hazel.input hh) (fun x y => 2^112*hh.atPoint x y) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hv : hh.data.length ≤ 36+1 := by simpa [Alder.Input.data] using ht.1.1.1
  apply (Pine.grid_ok (by decide : 0 < bits) (Alder.shape_ok hh) hv false width).congr
  intro x y
  rw [Alder.Input.atPoint,Alder.value,Cedar.select,if_neg (by decide)]
  ring

theorem vec_ok (hm : m ∈ Icc 2 3) (b : Bool) : Rep (vec m b) 112 (vector m b) :=
  ⟨input_ok (tests b hm).2.1,input_ok (tests b hm).2.2⟩

theorem slope_ok (hm : m ∈ Icc 2 3) (b : Bool) : Rep (slope m b) 112 (factor m b) := by
  constructor
  · apply (input_ok (tests b hm).1).congr
    intro x y
    simp [factor]
  apply (Cedar.scalar_ok bits width (2^112)).congr
  intro x y
  norm_num [factor]

theorem growth_ok (b : Bool) : Cedar.Exact bits width (growth b)
    (fun x _ => 2^121*Stem.poly (coeff b) x) := by
  apply (Cedar.along_x bits width (a:=23) (Frond.length 24 (coeff b))).congr
  intro x y
  rw [short,Stem.poly]
  ring

set_option exponentiation.threshold 2048 in
theorem sharp {z : Code} {f : ℝ → ℝ → ℂ} (hu : Rep z 449 f) (hc : Hazel.check z = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ 1/(3*2^61) := by
  rw [Hazel.check,Bool.and_eq_true] at hc
  have hr := hu.re.bound hc.1 hx hy
  have hi := hu.im.bound hc.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^449)] at hr hi
  push_cast at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hr,hi])

end
end VortexM2.Larch
