import VortexM2.WisteriaStable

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


def Size (B : ℕ → ℂ) (δ : ℝ) := ∀ n ≤ 31, ‖B n‖ ≤ (2/7)^n*δ

theorem factor_bound (he : e ∈ Ioc (0:ℝ) (1/60)) (h : Size B₀ δ) (hn : n ∈ Icc 1 30) :
    ‖factor e n B₀‖ ≤ (2/7)^n*δ := by
  have hd (Z : ℂ) (j : ℕ) (hj : 1 ≤ j) : ‖Z/(j:ℂ)‖ ≤ ‖Z‖ := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast hj)
  obtain ⟨hl,hu⟩ := hn
  unfold factor
  refine (hd _ _ (by omega)).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  have ha : ‖(e:ℂ)*B₀ n‖ ≤ 1/60*((2/7)^n*δ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_mul he.2 (h n (by omega)) (norm_nonneg _) (by norm_num)
  have hh := (norm_add_le _ _).trans (add_le_add ((hd _ n hl).trans ha)
    ((hd _ (n+1) (by omega)).trans (h (n+1) (by omega))))
  rw [pow_succ] at hh
  linarith only [hh,(norm_nonneg _).trans (h n (by omega))]

theorem summand_bound (he : e ∈ Ioc (0:ℝ) (1/60)) (ht : ‖T‖ ≤ 2)
    (h : Size B₀ δ) (hc : 0 ≤ δ) (hj : j < 30) :
    ‖(-T)^(j+3)*factor e (j+1) B₀‖ ≤ 3*δ := by
  rw [norm_mul,norm_pow,norm_neg]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
    (factor_bound he h (show j+1 ∈ Icc 1 30 from ⟨by omega,by omega⟩))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show (2:ℝ)^(j+3)*((2/7)^(j+1)*δ) = (4/7)^j*(16/7)*δ by
    rw [pow_add,pow_succ (2/7:ℝ),show (4/7:ℝ) = 2*(2/7) by norm_num,mul_pow]
    ring]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4/7) (by norm_num) (n:=j)]) hc

end
end VortexM2.Wisteria
