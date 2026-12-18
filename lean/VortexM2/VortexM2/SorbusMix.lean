import VortexM2.SorbusMoments

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

theorem mix_error (hp : Profile m F M) (hd : Ulmus.window d)
    (h : Within B₀ B₁ δ) (hc : 0 ≤ δ) :
    ‖mix (d/m) (Maple.vector m F d) B₀-mix (d/m) (Maple.vector m F d) B₁‖ ≤
      650*(d/m)*δ := by
  let C := fun n => B₀ n-B₁ n
  have hq : mix (d/m) (Maple.vector m F d) B₀-mix (d/m) (Maple.vector m F d) B₁ =
      mix (d/m) (Maple.vector m F d) C := by
    apply sub_eq_iff_eq_add.mpr
    rw [Ulmus.plus]
    simp only [C,sub_add_cancel]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := coefficients h hc
  have hi := (hd.ratio hp.order.1).1
  have hs := scaled hp hd 0
  rw [pow_one] at hs
  have b₁ := mul_le_mul hs h₁ (norm_nonneg _) (by positivity)
  have b₂ := mul_le_mul (scaled hp hd 1) h₂ (norm_nonneg _) (by positivity)
  have b₃ := mul_le_mul (scaled hp hd 2) h₃ (norm_nonneg _) (by positivity)
  have b₄ := mul_le_mul (scaled hp hd 3) h₄ (norm_nonneg _) (by positivity)
  have b₅ := mul_le_mul (scaled hp hd 4) h₅ (norm_nonneg _) (by positivity)
  rw [← norm_mul] at b₁ b₂ b₃ b₄ b₅
  rw [hq,mix]
  have ha := (norm_sub_le _ _).trans (add_le_add b₁ b₂)
  have hb := (norm_add_le _ _).trans (add_le_add ha b₃)
  have hr := (norm_sub_le _ _).trans (add_le_add hb b₄)
  refine (norm_add_le _ _).trans ((add_le_add hr b₅).trans ?_)
  linarith only [mul_nonneg hi.le hc]

def responseAt (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (b : ℕ → ℂ) :=
  (mix (d/m) (Maple.vector m F d) b).re

theorem response_error (hp : Profile m F M) (hd : Ulmus.window d)
    (hx : x ∈ Icc start 96) (h : Within (powerSum m F (d*x)) B₁ δ) (hc : 0 ≤ δ) :
    |ray m F d x-main m F d x-responseAt m F d B₁| ≤ 24/10^19+650*(d/m)*δ := by
  refine (abs_sub_le _ _ _).trans (add_le_add (Ulmus.pointwise hp hd hx) ?_)
  rw [responseAt,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (mix_error hp hd h hc)

end
end VortexM2.Sorbus
