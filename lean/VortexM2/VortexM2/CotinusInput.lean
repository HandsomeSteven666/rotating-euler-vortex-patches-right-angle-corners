import VortexM2.CotinusDen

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


structure Input (U V : ℂ) (δ : ℝ) : Prop where
  close : ‖U-V‖ ≤ δ
  exact : ‖U‖ ≤ 2
  cap : ‖V‖ ≤ 2
  re : 0 ≤ U.re
  floor : 1/2^74 ≤ δ
  low : 1/81 ≤ ‖U‖
  top : δ ≤ 1/1000

theorem Input.nonneg (h : Input U V δ) : 0 ≤ δ := (norm_nonneg _).trans h.close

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


theorem Input.lower (h : Input U V δ) : 1/100 ≤ ‖V‖ ∧ 1/2 ≤ ‖V+1‖ ∧ 1/2 ≤ ‖D₃ V‖ := by
  have ht := Willow.norm_le_norm_sub_add (U+1) (V+1)
  have hr := Complex.re_le_norm (U+1)
  rw [Complex.add_re,Complex.one_re] at hr
  rw [add_sub_add_right_eq_sub] at ht
  exact ⟨by linarith only [h.close,h.top,h.low,Willow.norm_le_norm_sub_add U V],
    by linarith only [ht,hr,h.re,h.close,h.top],
    by linarith only [cubic_lower h.re,h.den,h.top,Willow.norm_le_norm_sub_add (D₃ U) (D₃ V)]⟩

theorem input (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi)
    (hc : ‖inner m F s-V‖ ≤ 1/2^74) : Input (inner m F s) V (1/2^74) := by
  obtain ⟨hl,hu,hr⟩ := inner_bounds hp hs
  rw [norm_sub_rev] at hc
  refine ⟨by rwa [norm_sub_rev],hu.trans (by norm_num),?_,hr,le_rfl,hl,by norm_num⟩
  linarith only [Willow.norm_le_norm_sub_add V (inner m F s),hc,hu]

end
end VortexM2.Cotinus
