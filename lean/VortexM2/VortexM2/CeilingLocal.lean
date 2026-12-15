import VortexM2.CeilingZone
import VortexM2.CeilingLip

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem pos (hd : d ∈ Zone) (hs : Regular d s) :
    0 < kernelN s y ∧ 0 < kernelDminus d t s y ∧ 0 < kernelDplus d t s y := by
  obtain ⟨_,hl,hr⟩ := regular_cos_angles ⟨hd.1.le,(phase hd).2⟩ hs.1 hs.2.1 hs.2.2
  exact ⟨rate_den hs.1 _,sub_pos.mpr (hl.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (hr.trans_le (Real.one_le_cosh _))⟩

theorem local_N (hs : s ∈ Ioc 0 (1/50)) :
    2*Real.log s-3/1000 ≤ Real.log (kernelN s (old s)) := by
  have hp := hs.1
  have h1 : 499/1000*s ≤ Real.sin (s/2) := by
    linarith only [sin_cubic_lower (half_pos hp).le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hs.2 2) hp.le,hp]
  have hx := short (s := s) ⟨hp,by linarith [hs.2]⟩
  have hn : 998/1000*s^2 ≤ kernelN s (old s) := by
    rw [radial,gap_eq]
    linarith only [pow_le_pow_left₀ (by positivity) h1 2,Wedge.cosh_low (old s),
      pow_le_pow_left₀ hp.le hx 2,sq_nonneg s]
  have h := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  linarith only [h,Tip.tangent (P := 1) (R := 998/1000) (by norm_num) (by norm_num),Real.log_one]

theorem local_cosh (hd : d ∈ Zone) (hs : Regular d s) (hu : s ≤ 2*d) :
    Real.cosh (old d-old s)-1 ≤ 122/100*(s-d)^2 := by
  have hx := local_lip hd ⟨hs.1.1,hu⟩
  have he : |s-d| ≤ d := abs_le.mpr ⟨by linarith [hs.1.1],by linarith⟩
  have hb := Tip.cosh_small ⟨abs_nonneg _,show |old d-old s| ≤ 1/50 by
    linarith only [hx,he,hd.2]⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [Real.cosh_abs,sq_abs] at hb
  rw [sq_abs,mul_pow,sq_abs] at h
  linarith only [h,hb,sq_nonneg (s-d)]

theorem local_P (hd : d ∈ Zone) (hs : Regular d s)
    (hh : Real.cosh (t-y)-1 ≤ 122/100*(s-d)^2) :
    Real.log (kernelDminus d t s y) ≤ 2*Real.log (s-d)+55/100 := by
  have hp := (pos (t := t) (y := y) hd hs).2.1
  have he : kernelDminus d t s y ≤ 172/100*(s-d)^2 := by
    unfold kernelDminus
    linarith only [hh,one_sub_cos_le_quad (s-d)]
  have h := Real.log_le_log hp he
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hs.2.1)),Real.log_pow] at h
  have ha : Real.log (172/100) ≤ 55/100 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 55/100) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  norm_num at h
  linarith only [h,ha]

theorem local_Q (hd : d ∈ Zone) (hs : Regular d s)
    (hh : Real.cosh (t-y)-1 ≤ 122/100*(s-d)^2) :
    Real.log (kernelDplus d t s y) ≤ 2*Real.log d+608/1000+
      688/1000*(s/d)^2-576/1000*(s/d) := by
  have hp := (pos (t := t) (y := y) hd hs).2.2
  have h0 := hd.1
  have he : kernelDplus d t s y ≤ 172/100*(s^2+d^2)-144/100*s*d := by
    unfold kernelDplus
    linarith only [hh,one_sub_cos_le_quad (s+d)]
  have ht := Tip.tangent hp (show 0 < 5/2*d^2 by positivity)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at ht
  norm_num at ht
  have ha : Real.log (5/2) ≤ 92/100 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 92/100) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h0)
  have h1 : d^2 * (s/d)^2 = s^2 := by rw [← mul_pow,mul_div_cancel₀ s h0.ne']
  have h2 : d^2 * (s/d) = s*d := by field_simp; ring
  linarith only [ht,he,h1,h2,mul_le_mul_of_nonneg_left ha (sq_nonneg d)]

end
end VortexM2.Ceiling
