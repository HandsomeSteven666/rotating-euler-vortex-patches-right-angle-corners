import VortexM2.AcerSum

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

variable {ε δ : ℝ}

theorem attach (h : Track F a b s ε)
    (hg : ∀ x ∈ Icc a b, ∃ v, HasDerivAt P v x ∧ |G x-F x-v| ≤ δ) :
    Track G a b (s+(P b-P a)) (ε+δ*(b-a)) := by
  induction h with
  | @step a b ε g hab ht =>
    rw [← add_mul,← add_sub_add_comm]
    apply Track.step (fun t => g t+P t) hab
    intro x hx
    obtain ⟨v,hv,hh⟩ := ht x hx
    obtain ⟨u,hu,hs⟩ := hg x hx
    refine ⟨v+u,hv.add hu,?_⟩
    rw [show G x-(v+u)=F x-v+(G x-F x-u) by ring]
    exact (abs_add_le _ _).trans (add_le_add hh hs)
  | @join a b c v w ε η hab hbc _ _ ih₁ ih₂ =>
    have hl := ih₁ (fun x hx => hg x (Icc_subset_Icc le_rfl hbc hx))
    have hr := ih₂ (fun x hx => hg x (Icc_subset_Icc hab le_rfl hx))
    rw [show v+w+(P c-P a)=v+(P b-P a)+(w+(P c-P b)) by ring,
      show ε+η+δ*(c-a) = (ε+δ*(b-a))+(η+δ*(c-b)) by ring]
    exact Track.join hab hbc hl hr
  | @round a b v w ε η _ hd ih =>
    apply (ih hg).round
    rw [add_sub_add_right_eq_sub]
    linarith only [hd]

def polynomialAt (a b x : ℝ) := x*a+x^2/2*(b-a)

theorem poly_deriv (a b x : ℝ) :
    HasDerivAt (polynomialAt a b) (a+x*(b-a)) x := by
  have h := hasDerivAt_id' x
  convert (h.mul_const a).add (((h.pow 2).div_const 2).mul_const (b-a)) using 1
  norm_num

def primitive (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  polynomialAt (extra m F d 0) (extra m F d 1)

theorem derivative (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :
    HasDerivAt (primitive m F d) (extra m F d x) x := by
  rw [direct m F d x]
  exact poly_deriv _ _ x

theorem difference (m : ℕ) (F : ℝ → ℝ) (d a b : ℝ) :
    primitive m F d b-primitive m F d a = (b-a)*extra m F d ((a+b)/2) := by
  rw [direct m F d ((a+b)/2),primitive,polynomialAt,polynomialAt]
  ring

end
end VortexM2.Acer
