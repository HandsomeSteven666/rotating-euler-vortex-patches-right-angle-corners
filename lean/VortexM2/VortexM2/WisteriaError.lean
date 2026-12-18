import VortexM2.WisteriaFactor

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


theorem term_bound (he : e ∈ Ioc (0:ℝ) (1/60)) (ht : ‖T‖ ≤ 2)
    (h : Size B₀ δ) (hc : 0 ≤ δ) : ‖term e T B₀‖ ≤ 92*δ := by
  have h₀ : ‖(e:ℂ)*B₀ 0‖ ≤ 1/60*((2/7)^0*δ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_mul he.2 (h 0 (by decide)) (norm_nonneg _) (by norm_num)
  have ha : ‖B₀ 1-(e:ℂ)*B₀ 0/2‖ ≤ δ/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,Complex.norm_ofNat]
    linarith only [h 1 (by decide),h₀,hc]
  have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 2) ha (norm_nonneg _) (by norm_num)
  rw [← norm_pow,← norm_mul] at hh
  rw [term]
  refine (norm_add_le _ _).trans ((add_le_add hh
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hi =>
      summand_bound he ht h hc (Finset.mem_range.mp hi)))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  linarith only [hc]

theorem term_sub (e : ℝ) (T : ℂ) (B A : ℕ → ℂ) :
    term e T B-term e T A = term e T (fun n => B n-A n) := by
  unfold term
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  refine congrArg₂ (·+·) (by ring) (Finset.sum_congr rfl ?_)
  intro i _
  unfold factor
  ring

theorem mix_bound (hp : Profile m F M) (h : Band d x)
    (hs : Size (fun n => B₀ n-B₁ n) δ) (hc : 0 ≤ δ) :
    ‖mix (d/m) (vector m F d) B₀-mix (d/m) (vector m F d) B₁‖ ≤ 184*δ := by
  rw [mix,mix,add_sub_add_comm,term_sub,term_sub]
  refine (norm_add_le _ _).trans ((add_le_add
    (term_bound (h.win.ratio hp.order.1) (h.move hp false) hs hc)
    (term_bound (h.win.ratio hp.order.1) (h.move hp true) hs hc)).trans_eq (by ring))

theorem scaled_size (h : Band d x) (hw : Within B₀ B₁) :
    Size (fun n => scaled x B₀ n-scaled x B₁ n) (1/2^64) := by
  intro n hn
  simp only [scaled]
  rw [← mul_sub,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.xpos]
  have hb : x⁻¹ ≤ 1/7 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.left])
  refine (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h.xpos.le) hb _) (hw n hn)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (2/7:ℝ) = 1/7*2 by norm_num,mul_pow]
  ring

theorem accuracy (hp : Profile m F M) (h : Band d x) (hw : Within (moments m F (d*x)) B₁) :
    |main m F d x-(mix (d/m) (vector m F d) (scaled x B₁)).re| ≤ 13/10^18 := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (pointwise hp h) ?_).trans
    (by norm_num : (2:ℝ)/10^18+184*(1/2^64) ≤ 13/10^18))
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (mix_bound hp h (scaled_size h hw) (by norm_num))

end
end VortexM2.Wisteria
