import VortexM2.IlexAccept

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

open Willow (Close)
theorem close {v : Sage.Pair} (hc : cost v = true) (hy : y ∈ Icc (-1:ℝ) 1)
    (he : ‖Z-v.val y‖ ≤ 1/2^83) : Close Z (v.val y) 5 (1/2^83) := by
  rw [cost,decide_eq_true_eq] at hc
  have hb := Petal.max_norm (pair_ok v) (by norm_num) hy
  have hs : ‖v.val y‖ ≤ 4 := by
    have h : (((pair v).re.cost+(pair v).im.cost:ℤ):ℝ) ≤ 4*2^103 := by exact_mod_cast hc
    linarith only [h,hb]
  exact ⟨(Willow.norm_le_norm_sub_add _ _).trans ((add_le_add he hs).trans (by norm_num)),
    hs.trans (by norm_num),he⟩

def Bounds (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Sage.data m p
  let z := Reed.data m 3 p
  let l := Flax.coord (Flax.band 3) (Real.log (1/2))
  let w := Larch.data m false p
  let r := Larch.param false (Real.log (1/2))
  let k := Rowan.data m p
  let u := Rowan.coord (Real.log 96)
  Close (z.d.val l y) (v.left.d.val y) 5 (1/2^83) ∧
  Close (z.h.val l y) (v.left.h.val y) 5 (1/2^83) ∧
  Close (w.d.val r y) (v.right.d.val y) 5 (1/2^83) ∧
  Close (w.h.val r y) (v.right.h.val y) 5 (1/2^83) ∧
  Close (k.d.val u y) (v.top.d.val y) 5 (1/2^83) ∧
  Close (k.h.val u y) (v.top.h.val y) 5 (1/2^83)

theorem values (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bounds m p y := by
  have hs := (ready hm).2 p
  simp only [sized,size,Bool.and_eq_true] at hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Sage.bound hm p hy
  exact ⟨close hs.1.1.1 hy h₁,close hs.1.1.2 hy h₂,close hs.1.2.1 hy h₃,
    close hs.1.2.2 hy h₄,close hs.2.1 hy h₅,close hs.2.2 hy h₆⟩

end
end VortexM2.Ilex
