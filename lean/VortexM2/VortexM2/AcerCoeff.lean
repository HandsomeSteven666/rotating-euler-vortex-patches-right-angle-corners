import VortexM2.AcerRoots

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

def coeffs (ω : ℂ) := (ω^2*first (initial ω),ω^2*slope ω,ω^2*next (initial ω))

theorem coefficients_two : coeffs (root 2 1) = (-1,-1/4-9*I/4,1/4) := by
  rw [two,coeffs,slope,velocity,first,next,linear,initial]
  norm_num
  ring

theorem coefficients_three :
    let a := root 3 1
    let b := root 3 2
    a^2*first (initial a)+b^2*first (initial b) = 3/2 ∧
    a^2*slope a+b^2*slope b = 1/3+10*I/3 ∧
    a^2*next (initial a)+b^2*next (initial b) = -4/9 := by
  obtain ⟨ha,hc⟩ := three_pair
  have hd : conj (root 3 2) = -1-root 3 2 := by
    rw [ha,starRingEnd_self_apply,hc]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := factors (Lens.root_norm _ _) hc
  obtain ⟨h₄,h₅,h₆⟩ := factors (Lens.root_norm _ _) hd
  dsimp only
  rw [h₁,h₂,h₃,h₄,h₅,h₆,ha,hc]
  exact ⟨by ring,by ring,by ring⟩

def linearForm (e h : ℝ) (U a b c : ℂ) :=
  (e:ℂ)*moment 2 U*(a+(h:ℂ)*b)+(e:ℂ)^2*moment 3 U*c

theorem as_form (e h : ℝ) (ω U : ℂ) :
    approx e h ω U = linearForm e h U (coeffs ω).1 (coeffs ω).2.1 (coeffs ω).2.2 := by
  simp only [coeffs,linearForm,approx,line]
  ring

theorem sum_form (e h : ℝ) (U : ℂ) :
    approx e h (root 3 1) U+approx e h (root 3 2) U =
      linearForm e h U (3/2) (1/3+10*I/3) (-4/9) := by
  have hh := coefficients_three
  dsimp only at hh
  rw [as_form,as_form,← hh.1,← hh.2.1,← hh.2.2]
  simp only [linearForm,coeffs]
  ring

end
end VortexM2.Acer
