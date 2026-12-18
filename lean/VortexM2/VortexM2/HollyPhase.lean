import VortexM2.HollyChecks

open Filter Set
namespace VortexM2.Holly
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

open Willow (Close)
variable {q : Factors}

theorem small (ht : t ∈ Icc (32:ℝ) 128) : Grove.angle t ∈ Ioc (0:ℝ) (1/2^43) := by
  have hp : (2718/1000:ℝ)^32 ≤ Real.exp 32 := by
    rw [show (32:ℝ) = (32:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.pi_lt_four,hp.trans (Real.exp_le_exp.mpr ht.1)]

def angle (m : ℕ) (t : ℝ) := Grove.angle t/m

theorem scale_ok (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) (hc : initial m q = true) :
    |angle m t-q.e.val t| ≤ 1/2^88 := by
  simp only [initial,Bool.and_eq_true] at hc
  have hx : loc t ∈ Icc (-1:ℝ) 1 := by
    rw [loc]
    constructor <;> linarith only [ht.1,ht.2]
  have hh := sound hc.1.1.1 hx
  rw [show arg 0 2048 (loc t) = loc t by norm_num [arg],Int.cast_natCast] at hh
  have ha := (fit hp ht).angle
  rw [abs_sub_comm] at ha
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hm' : 0 < (m:ℝ) := by linarith only [hm]
  have he : |Grove.angle t-m*q.e.val t| ≤ 1/2^88 :=
    (abs_sub_le _ _ _).trans ((add_le_add ha hh).trans (by norm_num))
  rw [angle,div_sub' hm'.ne',abs_div,abs_of_pos hm',div_le_iff₀ hm']
  linarith only [he,hm]

theorem angle_ok (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) (hc : initial m q = true) :
    Close (angle m t) (q.e.eval (reduced t)) (1/2^43) (1/2^87) := by
  have he := scale_ok hp ht hc
  simp only [initial,Bool.and_eq_true] at hc
  have hy := word_ok hc.1.1.2 ht
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hm' : 0 < (m:ℝ) := by linarith only [hm]
  have ha := small ht
  refine Willow.close (α:=1/2^44) ?_ ?_ (by norm_num)
  · rw [Complex.norm_real,Real.norm_eq_abs,angle,abs_of_pos (div_pos ha.1 hm'),div_le_iff₀ hm']
    linarith only [ha.2,hm]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans ((add_le_add he hy).trans (by norm_num))

end
end VortexM2.Holly
