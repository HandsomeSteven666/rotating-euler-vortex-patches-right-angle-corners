import VortexM2.WisteriaLog

open Filter Set
namespace VortexM2.Wisteria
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
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}


def remainder (P C Q : ℂ) := C^2*(P^2*Q^31/31+(2-P)*P*Q^32/32)
def estimate (u C : ℂ) (r : ℝ) :=
  Cotinus.total 30 (1-u) (fun n => C^2*(C/((r:ℂ)-C))^n)

theorem rest (h : Small u C r) :
    series 31 u C r-estimate u C r = -remainder (1-u) C (ratio u C r) := by
  have hh := Cotinus.polynomial (1-u) C ((r:ℂ)-C) (C/((r:ℂ)-C)) (mul_div_cancel₀ _ h.ne) 30
  rw [sub_add_cancel,sub_sub_cancel] at hh
  simp only [series,estimate,ratio,mul_div_assoc,show 31+2 = 30+3 by decide,hh,
    add_sub_cancel_left]
  generalize 1-u = P
  simp only [Cotinus.residue,remainder,mul_pow]
  norm_num
  ring

theorem rest_bound (hc : ‖C‖ = 1) (hq : ‖Q‖ ≤ 1/4) (hp : ‖U‖ ≤ 1) :
    ‖remainder U C Q‖ ≤ ‖U‖*(1/4)^32 := by
  have he : ‖2-U‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [hp]
  rw [remainder,norm_mul,norm_pow,hc,one_pow,one_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have h₁ := mul_le_mul (show ‖U‖^2 ≤ ‖U‖ by rw [sq];exact mul_le_of_le_one_right (norm_nonneg _) hp)
    (pow_le_pow_left₀ (norm_nonneg _) hq 31) (by positivity) (norm_nonneg _)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right he (norm_nonneg U))
    (pow_le_pow_left₀ (norm_nonneg _) hq 32) (by positivity) (by positivity)
  linarith only [h₁,h₂,norm_nonneg U]

end
end VortexM2.Wisteria
