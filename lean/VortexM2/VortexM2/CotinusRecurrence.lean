import VortexM2.CotinusWeights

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

theorem step (z : ℂ) (n : ℕ) : Complex.logTaylor (n+1) z =
    Complex.logTaylor n z - (-z)^n/(n:ℂ) := by
  rw [Complex.logTaylor,Complex.logTaylor,Finset.sum_range_succ,pow_succ,show -z = (-1:ℂ)*z by ring,mul_pow]
  ring

theorem initial (P C w R : ℂ) (h : w*R=C) :
    ((w+C)^2-((1-P)*C)^2)*(Complex.logTaylor 3 (P*R)-P*R)+(1-(1-P)^2)*C^2*(P*R) =
    total 0 P (fun n => C^2*R^n)+(-P)^3*residue 0 P (fun n => C^2*R^n) := by
  subst C
  norm_num [Complex.logTaylor,Finset.sum_range_succ,total,residue]
  ring

theorem polynomial (P C w R : ℂ) (h : w*R=C) (n : ℕ) :
    ((w+C)^2-((1-P)*C)^2)*(Complex.logTaylor (n+3) (P*R)-P*R)+(1-(1-P)^2)*C^2*(P*R) =
    total n P (fun j => C^2*R^j)+(-P)^(n+3)*residue n P (fun j => C^2*R^j) := by
  induction n with
  | zero => exact initial P C w R h
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega,step,← neg_mul,mul_pow (-P)]
    have hm := move n P (fun j => C^2*R^j)
    rw [← algebra P C w R h] at hm
    unfold total at ih ⊢
    rw [Finset.sum_range_succ]
    linear_combination ih + (-P)^(n+3)*hm

end
end VortexM2.Cotinus
