import VortexM2.CotinusGap

open Filter Set
namespace VortexM2.Cotinus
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

open BoundaryLog (Small ratio series piece)
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def weight (n : ℕ) (B : ℕ → ℂ) :=
  2 * (B n / (n:ℂ) + B (n+1) / (↑(n+1:ℕ):ℂ)) / (↑(n+2:ℕ):ℂ)
def residue (n : ℕ) (P : ℂ) (B : ℕ → ℂ) :=
  B (n+1) / (↑(n+1:ℕ):ℂ) + (2-P)*B (n+2) / (↑(n+2:ℕ):ℂ)

def total (n : ℕ) (P : ℂ) (B : ℕ → ℂ) :=
  P^2*(B 1-B 0/2)+∑ j ∈ Finset.range n, (-P)^(j+3)*weight (j+1) B

theorem move (n : ℕ) (P : ℂ) (B : ℕ → ℂ) :
    residue n P B - (B (n+1)+2*B (n+2)+P*(2-P)*B (n+3))/(↑(n+3:ℕ):ℂ) =
      weight (n+1) B + (-P)*residue (n+1) P B := by
  unfold residue weight
  have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have h₃ : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  simp only [show n+1+1 = n+2 by omega,show n+1+2 = n+3 by omega]
  push_cast
  field_simp
  ring

theorem algebra (P C w R : ℂ) (h : w*R=C) (n : ℕ) :
    ((w+C)^2-((1-P)*C)^2)*R^(n+3) =
      C^2*R^(n+1)+2*(C^2*R^(n+2))+P*(2-P)*(C^2*R^(n+3)) := by
  subst C
  ring

end
end VortexM2.Cotinus
