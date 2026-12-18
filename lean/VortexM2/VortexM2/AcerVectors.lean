import VortexM2.AcerRange

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}
theorem coordinate (hd : band d) : centerZ d ∈ Icc 0 (1/14) := by
  apply Wall.zbound hd.phase (by norm_num)
  rw [show (1:ℝ)-14 = -((13:ℕ)*1:ℝ) by norm_num,Real.exp_neg,Real.exp_nat_mul,← one_div]
  have hh : Real.exp 1 ≤ 2719/1000 := by linarith only [Real.exp_one_lt_d9]
  have hv := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (Real.exp 1)^13)
    (pow_le_pow_left₀ (Real.exp_pos _).le hh 13)
  exact le_trans (by linarith only [hd.2]) hv

theorem center (hd : tiny d) : centerZ d ∈ Icc 0 (1/19) := by
  apply Wall.zbound hd.phase (by norm_num)
  rw [show (1:ℝ)-19 = -((18:ℕ)*1:ℝ) by norm_num,Real.exp_neg,Real.exp_nat_mul,← one_div]
  have hh : Real.exp 1 ≤ 2719/1000 := by linarith only [Real.exp_one_lt_d9]
  have hv := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (Real.exp 1)^18)
    (pow_le_pow_left₀ (Real.exp_pos _).le hh 18)
  exact le_trans (by linarith only [hd.2]) hv

theorem height (hp : Profile m F M) (hd : band d)
    (hz : centerZ d ∈ Icc 0 a) :
    |F d/d-1| ≤ a*3+1/10000*4 := by
  have hg := hp.graph.frame
  have hx := Bridge.zmem hd.phase
  have hh : |mellinQ (Sepal.source m) (centerZ d)-1| ≤ a*3 := by
    rw [mellinQ,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg hz.1]
    exact mul_le_mul hz.2 (hg.bound _ hx) (abs_nonneg _) (hz.1.trans hz.2)
  have hu : d/(2*Real.pi) ≤ 1/10000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_three,hd.2]
  rw [hg.graph _ hd.phase,centerA,mul_assoc,mul_div_cancel_left₀ _ hd.1.ne',
    show ∀ a b : ℝ, (1-a)*b-1=(b-1)-a*b by intros;ring]
  refine (abs_sub _ _).trans (add_le_add hh ?_)
  rw [abs_mul,abs_of_pos (div_pos hd.1 (by positivity))]
  exact mul_le_mul hu (hg.q hx) (abs_nonneg _) (by norm_num)

theorem vector (hp : Profile m F M) (hd : band d)
    (hz : centerZ d ∈ Icc 0 a) :
    ‖Maple.vector m F d-linear 1‖ ≤ a*3+1/10000*4+1/1000 := by
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : 0 < (m:ℝ) := by linarith only [hm]
  have hx : d/m ∈ Ioc (0:ℝ) (1/10^5) :=
    ⟨div_pos hd.1 hn,(div_le_iff₀ hn).mpr (by linarith only [hd.2,hm])⟩
  have hc := hp.graph.frame.cap _ hd.phase
  have hy : F d/d ∈ Icc (0:ℝ) 5 :=
    ⟨div_nonneg hc.1 hd.1.le,(div_le_iff₀ hd.1).mpr hc.2.2⟩
  have he := Aspen.vector_eq m F (Sap.time d)
  rw [Bud.angle,Grove.recover hd.1] at he
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Fir.linearize hx hy) le_rfl).trans ?_)
  rw [linear,linear,neg_sub_neg,add_sub_add_right_eq_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith only [height hp hd hz]

theorem near (hp : Profile m F M) (hd : tiny d) :
    ‖Maple.vector m F d-linear 1‖ ≤ 4/25 :=
  (vector hp hd.sub (center hd)).trans (by norm_num)

theorem local_bound (hp : Profile m F M) (hd : band d) :
    ‖Maple.vector m F d-linear 1‖ ≤ 2/9 :=
  (vector hp hd (coordinate hd)).trans (by norm_num)

theorem baseline : ‖linear 1‖ ≤ 71/50 := by
  have h : ‖linear 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [linear]
  nlinarith only [h]

theorem short (hp : Profile m F M) (hd : tiny d) :
    ‖Maple.vector m F d‖ ≤ 8/5 :=
  (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (near hp hd) baseline).trans (by norm_num))

theorem bound (hp : Profile m F M) (hd : band d) :
    ‖Maple.vector m F d‖ ≤ 2 :=
  (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (local_bound hp hd) baseline).trans (by norm_num))

end
end VortexM2.Acer
