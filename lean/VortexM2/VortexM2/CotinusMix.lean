import VortexM2.CotinusBound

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


theorem term_bound (he : e ∈ Ioc (0:ℝ) (1/60)) (ht : ‖T‖ ≤ 3)
    (h : Within B₀ B₁ δ) (hc : 0 ≤ δ) :
    ‖term e T (fun i => B₀ i-B₁ i)‖ ≤ 51000*δ := by
  have ha : ‖B₀ 1-B₁ 1-(B₀ 0-B₁ 0)/2‖ ≤ 14848*δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,Complex.norm_ofNat]
    linarith only [h 1 (by decide),h 0 (by decide)]
  have hb : ‖(e:ℂ)*T^2‖ ≤ 1/60*3^2 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_mul he.2 (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) (by norm_num)
  have hh := mul_le_mul hb ha (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at hh
  rw [term]
  refine (norm_add_le _ _).trans ((add_le_add hh
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hi =>
      summand_bound he ht h hc (Finset.mem_range.mp hi)))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  linarith only [hc]

theorem mix_error (hp : Profile m F M) (hd : window d)
    (h : Within B₀ B₁ δ) (hc : 0 ≤ δ) :
    ‖mix (d/m) (Maple.vector m F d) B₀-mix (d/m) (Maple.vector m F d) B₁‖ ≤
      102000*δ := by
  let C := fun n => B₀ n-B₁ n
  have hq : mix (d/m) (Maple.vector m F d) B₀-mix (d/m) (Maple.vector m F d) B₁ =
      mix (d/m) (Maple.vector m F d) C := by
    apply sub_eq_iff_eq_add.mpr
    rw [plus]
    simp only [C,sub_add_cancel]


  rw [hq,mix]
  refine (norm_add_le _ _).trans ((add_le_add
    (term_bound (hd.ratio hp.order.1) (movement hp hd false) h hc)
    (term_bound (hd.ratio hp.order.1) (movement hp hd true) h hc)).trans_eq (by ring))

def responseAt (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (b : ℕ → ℂ) :=
  (mix (d/m) (Maple.vector m F d) b).re

theorem response_error (hp : Profile m F M) (hd : window d)
    (hx : x ∈ Icc start 96) (h : Within (powerSum m F (d*x)) B₁ δ) (hc : 0 ≤ δ) :
    |ray m F d x-main m F d x-responseAt m F d B₁| ≤ 4/10^19+102000*δ := by
  refine (abs_sub_le _ _ _).trans (add_le_add (pointwise hp hd hx) ?_)
  rw [responseAt,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (mix_error hp hd h hc)

end
end VortexM2.Cotinus
