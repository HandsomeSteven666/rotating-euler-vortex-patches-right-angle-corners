import VortexM2.CotinusInput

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

variable (hin : Input U V δ) (he : Laws m U B₀) (hv : Residual m V B₁)
include hin he hv

theorem zero_error : ‖B₀ 0-B₁ 0‖ ≤ 1024*δ := by
  have ht : ‖target m U-target m V‖ ≤ δ := by
    unfold target
    split <;> simp only [neg_sub_neg,← map_sub,Complex.norm_conj]
    · exact hin.close
    rw [norm_sub_rev]
    exact hin.close
  have hinit : ‖B₀ 0‖ ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖U‖ by linarith only [hin.low])
    rw [← norm_mul,he.first,target]
    split <;> simp only [norm_neg,Complex.norm_conj] <;> linarith only [hin.low]
  have hu : ‖(V-U)*B₀ 0‖ ≤ δ*2 := by
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul hin.close hinit (norm_nonneg _) hin.nonneg
  have hh := (norm_sub_le ((V-U)*B₀ 0+(target m U-target m V)) _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hu ht)) hv.first)
  rw [show (V-U)*B₀ 0+(target m U-target m V)-(V*B₁ 0-target m V) = V*(B₀ 0-B₁ 0) by
    linear_combination -he.first,norm_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hin.lower.1 (norm_nonneg (B₀ 0-B₁ 0)),hin.floor]

theorem two_error (hm : m = 2) (hn : n < 16) :
    1/2*‖B₀ (n+1)-B₁ (n+1)‖ ≤ 81*δ+‖B₀ n-B₁ n‖ := by
  have hu : ‖(V-U)*B₀ (n+1)‖ ≤ δ*80 := by
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul hin.close (he.bound _ (by omega)) (norm_nonneg _) hin.nonneg
  have hh := (norm_sub_le ((V-U)*B₀ (n+1)-(B₀ n-B₁ n)) _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hu le_rfl)) (hv.two hm n hn))
  rw [show (V-U)*B₀ (n+1)-(B₀ n-B₁ n)-((V+1)*B₁ (n+1)+B₁ n) =
      (V+1)*(B₀ (n+1)-B₁ (n+1)) by linear_combination -he.two hm n,norm_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hin.lower.2.1
    (norm_nonneg (B₀ (n+1)-B₁ (n+1))),hin.floor]

theorem three_error (hm : m = 3) (hn : n < 16) :
    1/2*‖B₀ (n+1)-B₁ (n+1)‖ ≤ 561*δ+5*‖B₀ n-B₁ n‖+‖before B₀ n-before B₁ n‖ := by
  have hu : ‖(D₃ V-D₃ U)*B₀ (n+1)‖ ≤ 5*δ*80 := by
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul hin.den (he.bound _ (by omega)) (norm_nonneg _) (mul_nonneg (by norm_num) hin.nonneg)
  have ha := hin.coef n
  have hw : ‖(factor V n-factor U n)*B₀ n‖ ≤ 2*δ*80 := by
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul ha.2 (he.bound _ (by omega)) (norm_nonneg _) (mul_nonneg (by norm_num) hin.nonneg)
  have ht : ‖factor V n*(B₀ n-B₁ n)‖ ≤ 5*‖B₀ n-B₁ n‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ha.1 (norm_nonneg _)
  have hu' := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hu hw)) ht)
  have hh := (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ (before B₀ n-before B₁ n)).trans (add_le_add hu' le_rfl)) (hv.three hm n hn))
  have hin₃ := he.three hm n
  unfold expr at hin₃ hh
  rw [show (D₃ V-D₃ U)*B₀ (n+1)+(factor V n-factor U n)*B₀ n-factor V n*(B₀ n-B₁ n)-
      (before B₀ n-before B₁ n)-(D₃ V*B₁ (n+1)+(factor V n*B₁ n+before B₁ n)) =
      D₃ V*(B₀ (n+1)-B₁ (n+1)) by linear_combination -hin₃,norm_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hin.lower.2.2
    (norm_nonneg (B₀ (n+1)-B₁ (n+1))),hin.floor]

end
end VortexM2.Cotinus
