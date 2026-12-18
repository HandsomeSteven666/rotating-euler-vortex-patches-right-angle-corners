import VortexM2.PrunusStable

open Filter Set
namespace VortexM2.Sorbus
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

variable {ε δ : ℝ}

/-- Refine a path at an arbitrary intermediate point, conserving both totals. -/
theorem split (h : Track F a b s ε) (hc : c ∈ Icc a b) :
    ∃ l r μ ν, Track F a c l μ ∧ Track F c b r ν ∧ l+r = s ∧ μ+ν = ε := by
  induction h with
  | @step a b ε P hab hp =>
    exact ⟨_,_,_,_,Track.step P hc.1 (fun x hx => hp x (Icc_subset_Icc le_rfl hc.2 hx)),
      Track.step P hc.2 (fun x hx => hp x (Icc_subset_Icc hc.1 le_rfl hx)),by ring,by ring⟩
  | @join a b d u v μ ν hab hbd hl hr il ir =>
    rcases le_total c b with he|he
    · obtain ⟨l,r,p,q,h₁,h₂,rfl,rfl⟩ := il ⟨hc.1,he⟩
      exact ⟨_,_,_,_,h₁,Track.join he hbd h₂ hr,by ring,by ring⟩
    obtain ⟨l,r,p,q,h₁,h₂,rfl,rfl⟩ := ir ⟨he,hc.2⟩
    exact ⟨_,_,_,_,Track.join hab he hl h₁,h₂,by ring,by ring⟩
  | @round a b u v μ ν _ hd ih =>
    obtain ⟨l,r,p,q,h₁,h₂,rfl,rfl⟩ := ih hc
    refine ⟨v-r,r,ν-q,q,h₁.round ?_,h₂,by ring,by ring⟩
    rw [show l-(v-r) = l+r-v by ring]
    linarith only [hd]

/-- A second certified primitive may use an unrelated partition. -/
theorem attach (hf : Track F a b s ε) (hg : Track (fun x => G x-F x) a b t δ) :
    Track G a b (s+t) (ε+δ) := by
  induction hg generalizing s ε with
  | step P _ hp => exact Acer.attach hf hp
  | @join a b c u v μ ν hab hbc _ _ il ir =>
    obtain ⟨l,r,p,q,h₁,h₂,rfl,rfl⟩ := split hf ⟨hab,hbc⟩
    rw [add_add_add_comm l r u v,add_add_add_comm p q μ ν]
    exact Track.join hab hbc (il h₁) (ir h₂)
  | @round a b u v μ ν _ hd ih =>
    apply (ih hf).round
    rw [add_sub_add_left_eq_sub]
    linarith only [hd]

end
end VortexM2.Sorbus
