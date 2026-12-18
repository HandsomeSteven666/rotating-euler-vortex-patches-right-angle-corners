import VortexM2.ElmOther

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {ε δ : ℝ}

theorem perturb (h : Track F a b s ε) (he : ∀ x ∈ Icc a b, |G x-F x| ≤ δ) :
    Track G a b s (ε+δ*(b-a)) := by
  induction h with
  | @step a b ε g hab hg =>
    rw [← add_mul]
    apply Track.step g hab
    intro x hx
    obtain ⟨v,hv,hh⟩ := hg x hx
    exact ⟨v,hv,(abs_sub_le _ _ _).trans ((add_le_add (he x hx) hh).trans_eq (add_comm _ _))⟩
  | @join a b c v w ε η hab hbc _ _ ih₁ ih₂ =>
    have hl := ih₁ (fun x hx => he x (Icc_subset_Icc le_rfl hbc hx))
    have hr := ih₂ (fun x hx => he x (Icc_subset_Icc hab le_rfl hx))
    rw [show ε+η+δ*(c-a) = (ε+δ*(b-a))+(η+δ*(c-b)) by ring]
    exact Track.join hab hbc hl hr
  | @round a b v w ε η _ hd ih =>
    apply (ih he).round
    linarith only [hd]

theorem transfer (hp : Profile m F M) (hd : late d)
    (h : Track (main m F d) start 96 y (55/10^14)) :
    Track (ray m F d) start (ceiling d) y (79/10^14) := by
  rw [hd.ceiling_eq]
  apply (perturb h (fun _ hx => deficit hp hd hx)).round
  rw [sub_self,abs_zero,start]
  linarith only [hd.2]

theorem transfer2 (hi : 8 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1)
    (h : Track (main 2 initialNewtonProfile (Limit.angle (place i x))) start 96 y (55/10^14)) :
    let d := Limit.angle (place i x)
    Track (ray 2 initialNewtonProfile d) start (ceiling d) y (79/10^14) :=
  transfer Aspen.two (later hi hx) h

theorem transfer3 (hi : 8 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1)
    (h : Track (main 3 Solo.F (Limit.angle (place i x))) start 96 y (55/10^14)) :
    let d := Limit.angle (place i x)
    Track (ray 3 Solo.F d) start (ceiling d) y (79/10^14) :=
  transfer Aspen.three (later hi hx) h

end
end VortexM2.Elm
