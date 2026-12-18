import VortexM2.WisteriaSupport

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


theorem cancel_q (h : Small u C r) (hc : ‖C‖ = 1) (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖(r:ℂ)^2-(u*C)^2‖*‖ratio u C r‖ ≤ 5/2*‖1-u‖ := by
  have hs : ‖(r:ℂ)+u*C‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    linarith only [hu,hr.2]
  have ha : ‖(1:ℂ)+ratio u C r‖ ≤ 5/4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [h.size]
  have he : ((r:ℂ)^2-(u*C)^2)*ratio u C r =
      ((r:ℂ)+u*C)*(1+ratio u C r)*((1-u)*C) := by
    linear_combination ((r:ℂ)+u*C)*BoundaryLog.factor_ratio h
  rw [← norm_mul,he,norm_mul,norm_mul,norm_mul,hc,mul_one]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hs ha (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

theorem log_error (h : Small u C r) (hc : ‖C‖ = 1) (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖piece u C r-series 31 u C r‖ ≤ ‖1-u‖*(3*(1/4)^32) := by
  rw [BoundaryLog.remove h,norm_mul]
  refine (mul_le_mul_of_nonneg_left (BoundaryLog.log_error h.size 31) (norm_nonneg _)).trans ?_
  rw [sq ‖ratio u C r‖,← mul_assoc,← mul_assoc]
  have ht := mul_le_mul (cancel_q h hc hu hr) h.size (norm_nonneg _) (by positivity)
  linarith only [ht,norm_nonneg (1-u)]

end
end VortexM2.Wisteria
