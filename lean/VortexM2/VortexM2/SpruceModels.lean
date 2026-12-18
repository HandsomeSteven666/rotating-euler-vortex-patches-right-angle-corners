import VortexM2.SpruceChecks

open Filter Set
namespace VortexM2.Spruce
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

open Laurel (band)
theorem right : Sage.Near (Flax.coord (band 4) (Real.log (1/2))) Sage.b₀ := by
  have h (t : ℝ) : Flax.coord (band 4) t = Larch.param false t := by
    norm_num [band,Larch.param,Larch.base,Flax.coord,Hazel.coord]
    ring
  rw [h]
  exact Sage.right

theorem upper : Sage.Near (Flax.coord (band 7) (Real.log 96)) Sage.c₀ := by
  have h (t : ℝ) : Flax.coord (band 7) t = Rowan.coord t := by
    norm_num [band,Flax.coord,Rowan.coord]
    ring
  rw [h]
  exact Sage.upper

def Bound (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := data m p
  let z := Ginkgo.data m 3 p
  let l := Flax.coord (band 3) (Real.log (1/2))
  let w := Ginkgo.data m 4 p
  let r := Flax.coord (band 4) (Real.log (1/2))
  let k := Ginkgo.data m 7 p
  let u := Flax.coord (band 7) (Real.log 96)
  ‖z.d.val l y-v.left.d.val y‖ ≤ 1/2^83 ∧ ‖z.h.val l y-v.left.h.val y‖ ≤ 1/2^83 ∧
  ‖w.d.val r y-v.right.d.val y‖ ≤ 1/2^83 ∧ ‖w.h.val r y-v.right.h.val y‖ ≤ 1/2^83 ∧
  ‖k.d.val u y-v.top.d.val y‖ ≤ 1/2^83 ∧ ‖k.h.val u y-v.top.h.val y‖ ≤ 1/2^83

theorem bound (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bound m p y := by
  have hc := passed hm p
  simp only [check,Bool.and_eq_true] at hc
  exact ⟨close Sage.left hc.1.1.1 hy, close Sage.left hc.1.1.2 hy,
    close right hc.1.2.1 hy, close right hc.1.2.2 hy,
    close upper hc.2.1 hy, close upper hc.2.2 hy⟩

theorem two (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) : Bound 2 p y :=
  bound Aspen.two.order p hy

theorem three (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) : Bound 3 p y :=
  bound Aspen.three.order p hy

end
end VortexM2.Spruce
