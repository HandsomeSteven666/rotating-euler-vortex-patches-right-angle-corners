import VortexM2.CotinusStable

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

open Ulmus (inner powerSum amplitude D₃ amplitude_eq)
open Acer (quotient denom)
open Lens (root)
open Prunus (target factor expr before)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

theorem movement (hp : Profile m F M) (hd : window d) (p : Bool) :
    ‖shift m F d p‖ ≤ 3 := by
  have h := Lime.near hp hd.full.phase p
  have he := (hd.ratio hp.order.1).1
  rw [gap hp hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_comm] at h
  exact le_of_mul_le_mul_right h he


theorem weight_bound (h : Within B₀ B₁ δ) (hn : n ∈ Icc 1 15) :
    ‖weight n (fun i => B₀ i-B₁ i)‖ ≤ 30720*14^n*δ := by
  have hd (Z : ℂ) (j : ℕ) (hj : 1 ≤ j) : ‖Z/(j:ℂ)‖ ≤ ‖Z‖ := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast hj)
  obtain ⟨hl,hu⟩ := hn
  unfold weight
  refine (hd _ _ (by omega)).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  have ha := (norm_add_le _ _).trans (add_le_add
    ((hd _ _ hl).trans (h n (by omega))) ((hd _ _ (show 1 ≤ n+1 by omega)).trans (h (n+1) (by omega))))
  rw [pow_succ] at ha
  linarith only [ha]

theorem summand_bound (he : e ∈ Ioc (0:ℝ) (1/60)) (ht : ‖T‖ ≤ 3)
    (h : Within B₀ B₁ δ) (hc : 0 ≤ δ) (hj : j < 15) :
    ‖(e:ℂ)^(j+2)*(-T)^(j+3)*weight (j+1) (fun i => B₀ i-B₁ i)‖ ≤ 3226*δ := by
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1,
    norm_neg]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ he.1.le he.2 _)
    (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) (by positivity))
    (weight_bound h (show j+1 ∈ Icc 1 15 from ⟨by omega,by omega⟩))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show (1/60:ℝ)^(j+2)*3^(j+3)*(30720*14^(j+1)*δ) = (7/10)^j*(16128/5)*δ by
    rw [pow_add,pow_add,pow_succ,show (7/10:ℝ) = 1/60*3*14 by norm_num,mul_pow,mul_pow]
    ring]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num) (n:=j)]) hc

end
end VortexM2.Cotinus
