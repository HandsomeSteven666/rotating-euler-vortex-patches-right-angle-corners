import VortexM2.SageChecks

open Filter Set
namespace VortexM2.Sage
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

def Bound (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := data m p
  let z := Reed.data m 3 p
  let l := Flax.coord (Flax.band 3) (Real.log (1/2))
  let w := Larch.data m false p
  let r := Larch.param false (Real.log (1/2))
  let k := Rowan.data m p
  let u := Rowan.coord (Real.log 96)
  ‖z.d.val l y-v.left.d.val y‖ ≤ 1/2^83 ∧ ‖z.h.val l y-v.left.h.val y‖ ≤ 1/2^83 ∧
  ‖w.d.val r y-v.right.d.val y‖ ≤ 1/2^83 ∧ ‖w.h.val r y-v.right.h.val y‖ ≤ 1/2^83 ∧
  ‖k.d.val u y-v.top.d.val y‖ ≤ 1/2^83 ∧ ‖k.h.val u y-v.top.h.val y‖ ≤ 1/2^83

theorem bound (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bound m p y := by
  have hl := Reed.passed hm (by decide : 3 < 4) p
  have hr := Larch.passed hm false p
  have hu := Rowan.passed hm p
  have hc := passed hm p
  simp only [check,Bool.and_eq_true] at hc
  exact ⟨left_ok hl.d hc.1.1.1 hy, left_ok hl.h hc.1.1.2 hy,
    right_ok right hr.d hc.1.2.1 hy, right_ok right hr.h hc.1.2.2 hy,
    right_ok upper hu.d hc.2.1 hy, right_ok upper hu.h hc.2.2 hy⟩

theorem two (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) : Bound 2 p y :=
  bound Aspen.two.order p hy

theorem three (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) : Bound 3 p y :=
  bound Aspen.three.order p hy

end
end VortexM2.Sage
