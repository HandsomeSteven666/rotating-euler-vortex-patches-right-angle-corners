import VortexM2.WisteriaPrice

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


def Within (b c : ℕ → ℂ) := ∀ n ≤ 31, ‖b n-c n‖ ≤ 2^n/2^64
def Residual (V : ℂ) (b : ℕ → ℂ) := ∀ n < 31, ‖V*b (n+1)-b n‖ ≤ 2^n/2^74

theorem law (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) (n : ℕ) :
    vector m F s*moments m F s (n+1) = moments m F s n ∧
      ‖moments m F s n‖ ≤ 2^n := by
  have hv := vec_low hm hs F
  have hn : vector m F s ≠ 0 := norm_pos_iff.mp (by linarith only [hv])
  constructor
  · rw [moments,moments,pow_succ' (vector m F s)⁻¹,mul_left_comm,
      ← mul_assoc (vector m F s),mul_inv_cancel₀ hn,one_mul]
  rw [moments,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul,norm_pow,norm_inv]
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div,div_le_iff₀ (by linarith only [hv])]
  linarith only [hv]

theorem stable (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi)
    (hc : ‖vector m F s-V‖ ≤ 1/2^77) (hv : Residual V B₁)
    (h₀ : ‖moments m F s 0-B₁ 0‖ ≤ 1/2^64) :
    Within (moments m F s) B₁ := by
  have hl : 3/5 ≤ ‖V‖ := by
    linarith only [vec_low hm hs F,Willow.norm_le_norm_sub_add (vector m F s) V,hc]
  intro n hn
  induction n with
  | zero => simpa only [pow_zero] using h₀
  | succ n ih =>
    have hz : ‖(V-vector m F s)*moments m F s (n+1)‖ ≤ 1/2^77*2^(n+1) := by
      rw [norm_mul,norm_sub_rev V]
      exact mul_le_mul hc (law hm hs F (n+1)).2 (norm_nonneg _) (by norm_num)
    have hq := (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hz (ih (by omega)))) (hv n (by omega)))
    rw [show (V-vector m F s)*moments m F s (n+1)+(moments m F s n-B₁ n)-
        (V*B₁ (n+1)-B₁ n) = V*(moments m F s (n+1)-B₁ (n+1)) by
        linear_combination -(law hm hs F n).1,norm_mul,pow_succ (2:ℝ) n] at hq
    rw [pow_succ]
    linarith only [hq,mul_le_mul_of_nonneg_right hl
      (norm_nonneg (moments m F s (n+1)-B₁ (n+1))),show 0 ≤ (2:ℝ)^n by positivity]

end
end VortexM2.Wisteria
