import VortexM2.GinkgoFast

open Filter Set
namespace VortexM2.Ginkgo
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

open Laurel (State region Xval Yval theta turn Near ideal time band point diff
  field_ok angle_ok step_max high_factor low_factor high_first high_second low_first low_second)

theorem split_restore {w : State} {D J H K N P : ℂ} (hp : Profile m F M) (hj : j < 8) (p : Bool)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : point j x ≤ 96) (hw : Near (ideal m (time (band j) x y)) w)
    (hc : Split (region j) w (Xval j x) (Yval j x) (theta m y) (turn m p y)
      D (diff j D J) H K N P) :
    let u := point j x
    let e := Laurel.phase y/m
    let g := Laurel.slope m j x y
    let B := (u:ℂ)*Laurel.vector m j F x y
    let T := Ash.shift m F (Laurel.phase y) p
    let T₀ := turn m p y
    ‖Oak.front 0 u e g B T (Laurel.scale j x D) (Laurel.scale j x (diff j D J))‖ ≤ 1/2^59 ∧
    ‖Oak.back 0 u e g B T (Laurel.scale j x D) (Hazel.adjust u T₀ H) (Hazel.adjust u T₀ (H+K))‖ ≤
      1/2^52 := by
  dsimp only
  have h := Laurel.field_ok hp j hx hy hw
  have ho := angle_ok hp hy
  have ht := Laurel.shift_ok hp hy p
  have hn := step_max j hx ha
  by_cases hf : j = 7
  · subst j
    have hu : 0 < point 7 x := Real.exp_pos _
    obtain ⟨hb,hd⟩ := high_factor hx
    simp only [Laurel.scale,diff,if_true,high_first hu,high_second hu]
    exact Ginkgo.transfer ⟨h,hb,hd,ho,ht⟩ hn hc
  obtain ⟨hb,hd⟩ := low_factor (show j < 7 by omega) hx
  simp only [Laurel.scale,if_neg hf,low_first,low_second]
  exact Ginkgo.transfer ⟨h,hb,hd,ho,ht⟩ hn hc

end
end VortexM2.Ginkgo
