import VortexM2.IlexBranch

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

theorem match_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Reed.result m F y-table m 9 y| ≤ 71/10^15 :=
  (abs_sub_le _ _ _).trans ((add_le_add (result hp hy) (compare (ready hp.order).1 hy)).trans
    (by norm_num))

theorem matched (hp : Profile m F M) : Reed.Match m F :=
  fun _ hy => (match_bound hp hy).trans (by norm_num)

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (Hazel.phase y)) start 96 (table m 9 y) (55/10^14) :=
  Reed.finish hp hy (matched hp y hy)

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 9 y-table m 9 y| ≤ 741/10^15 :=
  (abs_sub_le _ _ _).trans ((add_le_add (Reed.integral hp hy) (match_bound hp hy)).trans
    (by norm_num))

theorem window2 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 2 initialNewtonProfile 9 y-table 2 9 y| ≤ 741/10^15 :=
  integral Aspen.two hy

theorem window3 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 3 Solo.F 9 y-table 3 9 y| ≤ 741/10^15 :=
  integral Aspen.three hy

def Before (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i < 9, ∀ y ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i y)
    Track (ray m F d) start (ceiling d) (table m i y) (79/10^14)

theorem core (hp : Profile m F M) (hc : Before m F) : Lime.Core m F := by
  intro i hi y hy
  rcases lt_or_ge i 9 with hu|hu
  · exact hc i hu y hy
  have hi' : i = 9 := by omega
  subst i
  exact Elm.transfer hp (Elm.later (by decide : 8 ≤ 9) hy) (track hp hy)

end
end VortexM2.Ilex
