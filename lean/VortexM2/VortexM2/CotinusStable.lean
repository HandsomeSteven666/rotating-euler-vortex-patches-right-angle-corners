import VortexM2.CotinusSteps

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

def Within (b c : ℕ → ℂ) (δ : ℝ) :=
  ∀ n ≤ 16, ‖b n-c n‖ ≤ 1024*14^n*δ

theorem stable (hm : m ∈ Icc 2 3) (hi : Input U V δ)
    (he : Laws m U B₀) (hv : Residual m V B₁) : Within B₀ B₁ δ := by
  have hd := hi.nonneg
  suffices hh : ∀ n ≤ 16, ‖B₀ n-B₁ n‖ ≤ 1024*14^n*δ ∧
      ‖before B₀ n-before B₁ n‖ ≤ 1024*14^n*δ from fun n hn => (hh n hn).1
  intro n hn
  induction n with
  | zero =>
    simp only [before,if_true,sub_self,norm_zero,pow_zero,mul_one]
    exact ⟨zero_error hi he hv,by positivity⟩
  | succ n ih =>
    obtain ⟨a₀,b₀⟩ := ih (by omega)
    have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 14 by norm_num) (n:=n)) hd
    rw [pow_succ]
    constructor
    · obtain ⟨_,_⟩ := hm
      rcases (by omega : m = 2 ∨ m = 3) with ht|ht
      · linarith only [two_error hi he hv ht (show n < 16 by omega),a₀,hw,hd]
      linarith only [three_error hi he hv ht (show n < 16 by omega),a₀,b₀,hw,hd]
    simp only [before,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    linarith only [a₀,hw,hd]

end
end VortexM2.Cotinus
