import VortexM2.CornerCone

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

def cusp (d s : ℝ) := 4 + 2*(Real.log (8*d)-Real.log (s-d))

theorem close_log (hd : d ∈ Zone) (hs : Regular d s) (hu : s ≤ 8*d) :
    Tip.delta d (old d) s (old s) ≤ cusp d s := by
  have h0 := hd.1
  have h1 := hs.1.1
  have he : s ≤ 1/100 := by linarith only [hu,small hd]
  have hn := (Arc.pos (t := old d) (y := old s) (inner hd) hs).1
  have ha : kernelN s (old s) ≤ Real.exp 2 * (49/100*s^2) := by
    have hx := mul_self_le_mul_self (by norm_num) Tip.exp1
    rw [← Real.exp_add,one_add_one_eq_two] at hx
    have hb := size hs.1
    linarith only [(local_box hs.1 he).2.1,pow_le_pow_left₀ hb.1 hb.2.1 2,
      mul_le_mul_of_nonneg_right hx (sq_nonneg s),sq_nonneg s]
  have hm : 49/100*(s-d)^2 ≤ kernelDminus d (old d) s (old s) := by
    have hi : |s-d| ∈ Ioc 0 (1/100) := ⟨abs_pos.mpr (sub_ne_zero.mpr hs.2.1),
      abs_le.mpr ⟨by linarith [small hd],by linarith⟩⟩
    have h := Tip.cos_small hi
    rw [Real.cos_abs,sq_abs] at h
    unfold kernelDminus
    linarith only [h,sq_nonneg (s-d),Real.one_le_cosh (old d-old s)]
  have hp : 49/100*s^2 ≤ kernelDplus d (old d) s (old s) := by
    have hi : s+d ∈ Ioc 0 (1/100) := ⟨by positivity,by linarith [small hd]⟩
    unfold kernelDplus
    linarith only [Tip.cos_small hi,mul_pos h0 h1,sq_nonneg s,sq_nonneg d,
      Real.one_le_cosh (old d-old s)]
  have hf := Real.log_le_log hn ha
  have hg := Real.log_le_log (mul_pos (by norm_num) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr hs.2.1))) hm
  have hh := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hf
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hs.2.1)),Real.log_pow] at hg
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num at hf hg hh
  unfold Tip.delta kernelW cusp
  linarith only [hf,hg,hh,Real.log_le_log h1 hu]

theorem close_bound (hd : d ∈ Zone) (hs : Regular d s) (hu : s ≤ 8*d) :
    weight 2 (old s)*Tip.delta d (old d) s (old s) ≤ cusp d s := by
  have he : |s-d| ≤ 8*d := abs_le.mpr ⟨by linarith [hd.1,hs.1.1],by linarith [hd.1]⟩
  have h := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hs.2.1)) he
  rw [Real.log_abs] at h
  refine (mul_le_mul_of_nonneg_left (close_log hd hs hu)
    (show 0 ≤ weight 2 (old s) from (Real.exp_pos _).le)).trans ?_
  exact mul_le_of_le_one_left (by unfold cusp; linarith) (weight_le 2 (size hs.1).1)

end
end VortexM2.Corner
