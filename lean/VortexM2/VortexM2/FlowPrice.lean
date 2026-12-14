import VortexM2.FlowBound
import VortexM2.FlowCheck

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

variable {d h u : ℚ}

theorem anti_corr (H : ℝ) (hp : 0 < J) (hu : J ≤ T) :
    correction H T ≤ correction H J := by
  unfold correction
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num))))
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) (by norm_num)))

theorem den_le (d : ℚ) (hp : 0 < h) (hh : h < Panels.N) :
    den d h ≤ (topN d h:ℝ) := by
  have he := (Panels.sound hp.le hh).2
  have ht : 1 ≤ Real.exp (h:ℝ) := Real.one_le_exp_iff.mpr (by exact_mod_cast hp.le)
  have hi : Real.exp (h:ℝ)*1 ≤ Real.exp (h:ℝ)*(Panels.hi h:ℝ) :=
    mul_le_mul_of_nonneg_left (ht.trans he) (Real.exp_pos _).le
  have hh' : 1 ≤ Real.exp (h:ℝ)*(Panels.hi h:ℝ) := by linarith
  have hb := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hh')
  have hq : 0 < (Panels.hi h:ℝ) := (Real.exp_pos _).trans_le he
  unfold den topN
  push_cast
  rw [Real.cosh_eq,Real.exp_neg]
  have hu : 1/Real.exp (h:ℝ)-1/(Panels.hi h:ℝ) ≤ (Panels.hi h:ℝ)-Real.exp (h:ℝ) := by
    rw [div_sub_div _ _ (Real.exp_pos _).ne' hq.ne',div_le_iff₀ (by positivity)]
    linarith only [hb]
  rw [← one_div]
  linarith only [hu]

theorem score_ok (hm : 1 ≤ m) (hd : 0 < d) (hc : colOK m d h u = true) :
    0 < h ∧ column m d h ≤ (score m d h u:ℝ) := by
  simp only [colOK,decide_eq_true_eq] at hc
  obtain ⟨hp,hh,h1,h2,h3,h4,h5,h6⟩ := hc
  have he := Panels.sound h1 h2
  have hl : (1:ℝ) ≤ Panels.lo ((2/m)*h) := by exact_mod_cast h3
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn := den_le d hp hh
  have hj : 0 < (topN d h:ℝ) := (pos hd' _).trans_le hn
  have hu := Rat.cast_le (K := ℝ) |>.mpr h6
  rw [Rat.cast_mul] at hu
  have hx : Real.log (den d h/(d:ℝ)) ≤ u :=
    (Real.log_le_iff_le_exp (div_pos (pos hd' _) hd')).mpr
      ((div_le_iff₀ hd').mpr (hn.trans (hu.trans
        (mul_le_mul_of_nonneg_right (Panels.sound h4 h5).1 hd'.le))))
  have hw : weight m h = 1/Real.exp (((2/m)*h:ℚ):ℝ) := by
    push_cast
    rw [weight,neg_mul,Real.exp_neg,one_div]
  have hl' := one_div_le_one_div_of_le (by linarith : 0 < (Panels.lo ((2/m)*h):ℝ)) he.1
  have hu' := one_div_le_one_div_of_le (Real.exp_pos _) he.2
  have hk : 0 ≤ 1-1/(Panels.lo ((2/m)*h):ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr hl)
  have hcorr : 0 ≤ correction (h:ℝ) (topN d h) := by unfold correction; positivity
  have hv := Vertical.rate_pos hm
  refine ⟨hp,?_⟩
  rw [column,height,hw,score]
  simp only [coeff,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_natCast] at hl' hu' ⊢
  refine sub_le_sub (add_le_add (div_le_div_of_nonneg_right (sub_le_sub_left hu' _) hv.le) hx) ?_
  exact mul_le_mul (sub_le_sub_left hl' _) (anti_corr _ (pos hd' _) hn) hcorr (hk.trans (sub_le_sub_left hl' _))

#print axioms score_ok
end
end VortexM2.Flow
