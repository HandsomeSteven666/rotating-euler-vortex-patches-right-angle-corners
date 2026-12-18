import VortexM2.PrunusResidual

open Filter Set
namespace VortexM2.Prunus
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

open Ulmus (D₃ inner powerSum)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

structure Laws (m : ℕ) (z : ℂ) (b : ℕ → ℂ) : Prop where
  first : z*b 0 = target m z
  two : m = 2 → ∀ n, (z+1)*b (n+1) = -b n
  three : m = 3 → ∀ n, expr z b n = 0
  bound : ∀ n, ‖b n‖ ≤ 2

theorem laws (hp : Profile m F M) (hs : Ulmus.range s) :
    Laws m (inner m F s) (powerSum m F s) := by
  refine ⟨Ulmus.initial hp hs,?_,?_,Ulmus.trace_bound hp hs⟩
  · rintro rfl n
    exact Ulmus.two_step hp hs n
  rintro rfl n
  cases n with
  | zero =>
    simp only [expr,factor,before,if_true,zero_add,add_zero,Ulmus.first hp hs,neg_mul,
      neg_add_cancel]
  | succ n =>
    simp only [expr,factor,before,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [Ulmus.recurrence_three hp hs n]
    ring

structure Input (U V : ℂ) (δ : ℝ) : Prop where
  close : ‖U-V‖ ≤ δ
  exact : ‖U‖ ≤ 2
  localize : ‖V-1‖ ≤ 1/8
  floor : 1/2^66 ≤ δ

theorem Input.nonneg (h : Input U V δ) : 0 ≤ δ := (norm_nonneg _).trans h.close

theorem Input.cap (h : Input U V δ) : ‖V‖ ≤ 2 :=
  (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add h.localize (norm_one (α:=ℂ)).le).trans (by norm_num))

theorem Input.lower (h : Input U V δ) : 1/2 ≤ ‖V‖ ∧ 1 ≤ ‖V+1‖ ∧ 2 ≤ ‖D₃ V‖ := by
  have hb : ‖D₃ V-3‖ ≤ 1 := by
    rw [show D₃ V-3 = (V-1)*(V+2) by unfold D₃;ring,norm_mul]
    have ht : ‖V+2‖ ≤ 4 := (norm_add_le _ _).trans (by
      rw [Complex.norm_ofNat];linarith only [h.cap])
    exact (mul_le_mul h.localize ht (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ := Willow.norm_le_norm_sub_add 1 V
  have h₂ := Willow.norm_le_norm_sub_add 2 (V+1)
  have h₃ := Willow.norm_le_norm_sub_add 3 (D₃ V)
  rw [norm_one,norm_sub_rev] at h₁
  rw [Complex.norm_ofNat,norm_sub_rev,show V+1-2 = V-1 by ring] at h₂
  rw [Complex.norm_ofNat,norm_sub_rev] at h₃
  exact ⟨by linarith only [h.localize,h₁],by linarith only [h.localize,h₂],
    by linarith only [h₃,hb]⟩

theorem Input.den (h : Input U V δ) : ‖D₃ U-D₃ V‖ ≤ 5*δ := by
  rw [show D₃ U-D₃ V = (U+V+1)*(U-V) by unfold D₃;ring,norm_mul]
  have ht : ‖U+V+1‖ ≤ 5 := (norm_add_le _ _).trans (by
    rw [norm_one];linarith only [h.exact,h.cap,norm_add_le U V])
  exact mul_le_mul ht h.close (norm_nonneg _) (by norm_num)

theorem Input.coef (h : Input U V δ) (n : ℕ) :
    ‖factor V n‖ ≤ 5 ∧ ‖factor U n-factor V n‖ ≤ 2*δ := by
  unfold factor
  split
  · constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_ofNat,norm_one]
      linarith only [h.cap]
    rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul,Complex.norm_ofNat]
    linarith only [h.close]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [h.cap]
  rw [add_sub_add_right_eq_sub]
  linarith only [h.close,h.nonneg]

end
end VortexM2.Prunus
