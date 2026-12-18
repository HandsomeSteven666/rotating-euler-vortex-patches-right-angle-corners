import VortexM2.RedwoodBranch

open Filter Set
namespace VortexM2.Redwood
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
    |Sequoia.result m F y-table m 8 y| ≤ 76/10^15 :=
  (abs_sub_le _ _ _).trans ((add_le_add (result hp hy) (compare (ready hp.order) hy)).trans
    (by norm_num))

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (Limit.angle (place 8 y))) start 96 (table m 8 y) (55/10^14) := by
  rw [← Laurel.phase_eq]
  exact Sequoia.finish hp hy ((match_bound hp hy).trans (by norm_num))

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 8 y-table m 8 y| ≤ 91/10^14 := by
  have hd := Elm.later (by decide : 8 ≤ 8) hy
  have he := Elm.transfer hp hd (track hp hy)
  have ht := Track.join Lime.begins (Lime.before hd.phase) (Lime.first_interval hp hd.phase) he
  rw [zero_add] at ht
  have hh := ht.sound (Clover.integrable hp.order.1 hp.graph.frame hd.phase)
  have hl := Clover.strip_error hp.order hp.graph.frame hd.phase
  rw [Clover.strip] at hl
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hh).trans (by norm_num))

theorem window2 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 2 initialNewtonProfile 8 y-table 2 8 y| ≤ 91/10^14 :=
  integral Aspen.two hy

theorem window3 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 3 Solo.F 8 y-table 3 8 y| ≤ 91/10^14 :=
  integral Aspen.three hy

theorem covered (hp : Profile m F M) : Elm.Late m F := by
  intro i hi y hy
  obtain ⟨_,_⟩ := hi
  interval_cases i
  · exact track hp hy
  exact Ilex.track hp hy

theorem core (hp : Profile m F M) (hc : Elm.Early m F) : Lime.Core m F :=
  Elm.core hp hc (covered hp)

end
end VortexM2.Redwood
