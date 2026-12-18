import VortexM2.PineTest

open Filter Set
namespace VortexM2.Fir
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

theorem coordinate (hd : late d) : centerZ d ∈ Icc 0 (1/38) := by
  apply Wall.zbound hd.phase (by norm_num)
  rw [show (1:ℝ)-38 = -((37:ℕ)*1:ℝ) by norm_num,Real.exp_neg,Real.exp_nat_mul,← one_div]
  have hh : Real.exp 1 ≤ 2719/1000 := by linarith only [Real.exp_one_lt_d9]
  have hv := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (Real.exp 1)^37)
    (pow_le_pow_left₀ (Real.exp_pos _).le hh 37)
  exact le_trans (by linarith only [hd.2]) hv

theorem height (hp : Profile m F M) (hd : late d) : |F d/d-1| ≤ 2/25 := by
  have hg := hp.graph.frame
  have hz := coordinate hd
  have hx := Bridge.zmem hd.phase
  have hh : |mellinQ (Sepal.source m) (centerZ d)-1| ≤ 3/38 := by
    rw [mellinQ,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg hz.1]
    exact (mul_le_mul hz.2 (hg.bound _ hx) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hu : d/(2*Real.pi) ≤ 1/10000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_three,hd.2]
  rw [hg.graph _ hd.phase,centerA,mul_assoc,mul_div_cancel_left₀ _ hd.1.ne',
    show ∀ a b : ℝ, (1-a)*b-1=(b-1)-a*b by intros;ring]
  refine (abs_sub _ _).trans ((add_le_add hh ?_).trans
    (by norm_num : (3:ℝ)/38+1/10000*4 ≤ 2/25))
  rw [abs_mul,abs_of_pos (div_pos hd.1 (by positivity))]
  exact mul_le_mul hu (hg.q hx) (abs_nonneg _) (by norm_num)

theorem linearize (hx : x ∈ Ioc (0:ℝ) (1/10^5)) (hy : y ∈ Icc (0:ℝ) 5) :
    ‖(Sepal.expo x y-1)/(x:ℂ)-linear y‖ ≤ 1/1000 := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hb : ‖(y:ℂ)+Complex.I‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1,Complex.norm_I]
    linarith only [hy.2]
  have hc : ‖Sepal.exponent x y‖ ≤ x*6 := by
    rw [Sepal.exponent,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left hb hx.1.le
  have he := (Complex.norm_exp_sub_one_sub_id_le
    (hc.trans (by linarith only [hx.2]))).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2)
  rw [div_sub' hn,show (x:ℂ)*linear y = Sepal.exponent x y by
    rw [linear,Sepal.exponent,mul_neg,neg_mul],Sepal.expo,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx.1,div_le_iff₀ hx.1]
  linarith only [he,hx.1,mul_le_mul_of_nonneg_left hx.2 hx.1.le]

theorem vector (hp : Profile m F M) (hd : late d) :
    ‖Maple.vector m F d-linear 1‖ ≤ 1/12 := by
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
    ((add_le_add (linearize hx hy) le_rfl).trans ?_)
  rw [linear,linear,neg_sub_neg,add_sub_add_right_eq_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith only [height hp hd]

end
end VortexM2.Fir
