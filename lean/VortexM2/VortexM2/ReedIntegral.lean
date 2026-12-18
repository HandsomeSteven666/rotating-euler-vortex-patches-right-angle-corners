import VortexM2.ReedFinish

open Filter Set
namespace VortexM2.Reed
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

open Flax (band)
theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (Hazel.phase y)) start 96 (result m F y) (55/10^14) := by
  apply Fir.finish hp (Elm.later (by decide : 8 ≤ 9) hy) (lower hp hy) (Rowan.upper hp hy)
    (edge hp hy) (Rowan.edge hp hy) (charge hp hy)
  rw [result,Hazel.phase,sub_self,abs_zero,Rowan.error]
  norm_num

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 9 y-result m F y| ≤ 67/10^14 := by
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have he := Elm.perturb (track hp hy) (fun _ hx => Elm.deficit hp hd hx)
  rw [← hd.ceiling_eq] at he
  have ht := Track.join Lime.begins (Lime.before hd.phase) (Lime.first_interval hp hd.phase) he
  rw [zero_add] at ht
  have hh := ht.sound (Clover.integrable hp.order.1 hp.graph.frame hd.phase)
  rw [hd.ceiling_eq] at hh
  have hc : Hazel.phase y ≤ 1/2^105 := by
    rw [Hazel.phase,← Willow.phase_eq]
    exact (Willow.small hy).2
  have hl := Clover.strip_error hp.order hp.graph.frame hd.phase
  rw [Clover.strip,hd.ceiling_eq] at hl
  refine (abs_sub_le _ _ _).trans ((add_le_add hl hh).trans ?_)
  rw [Lime.start]
  linarith only [hc]

theorem two (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 2 initialNewtonProfile 9 y-result 2 initialNewtonProfile y| ≤ 67/10^14 :=
  integral Aspen.two hy

theorem three (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 3 Solo.F 9 y-result 3 Solo.F y| ≤ 67/10^14 :=
  integral Aspen.three hy

end
end VortexM2.Reed
