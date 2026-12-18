import VortexM2.CotinusRecurrence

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

def term (e : ℝ) (T : ℂ) (B : ℕ → ℂ) :=
  (e:ℂ)*T^2*(B 1-B 0/2) +
    ∑ j ∈ Finset.range 15, (e:ℂ)^(j+2)*(-T)^(j+3)*weight (j+1) B

theorem first (e : ℝ) (T : ℂ) (B : ℕ → ℂ) :
    total 15 ((e:ℂ)*T) B = (e:ℂ)*term e T B := by
  unfold total term
  rw [mul_add,Finset.mul_sum]
  refine congrArg₂ (·+·) (by ring) (Finset.sum_congr rfl ?_)
  intro i _
  rw [← mul_neg,mul_pow]
  ring

theorem identity (hc : (r:ℂ)-C ≠ 0) (hg : 1-u = (e:ℂ)*T) :
    series 16 u C r-(e:ℂ)*term e T (fun n => C^2*(C/((r:ℂ)-C))^n) =
      (-(1-u))^18*residue 15 (1-u) (fun n => C^2*(C/((r:ℂ)-C))^n) := by
  have hh := polynomial (1-u) C ((r:ℂ)-C) (C/((r:ℂ)-C)) (mul_div_cancel₀ _ hc) 15
  rw [sub_add_cancel,sub_sub_cancel] at hh
  simp only [series,ratio,mul_div_assoc,← first,← hg]
  exact sub_eq_of_eq_add' hh

end
end VortexM2.Cotinus
