import VortexM2.CornerPair

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem outside (hd : d ∈ Zone) (hs : Regular d s) {b k a : ℝ}
    (hb : 0 ≤ b) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hl : b*s^2 ≤ kernelDminus d (old d) s (old s)) (he : 2*d ≤ a*b^2*s)
    (ht : 108/100*old s*s + d*s/2 ≤ k*kernelDminus d (old d) s (old s)) :
    weight 2 (old s)*Tip.delta d (old d) s (old s) ≤ (2*k+a)*(d/s) := by
  have h0 := hd.1
  have h1 := hs.1.1
  obtain ⟨hn,hp,_⟩ := Arc.pos (y := old s) (t := old d) (inner hd) hs
  have hh : kernelDplus d (old d) s (old s)-kernelDminus d (old d) s (old s) =
      2*Real.sin s*Real.sin d := by
    unfold kernelDplus kernelDminus
    rw [Real.cos_add,Real.cos_sub]
    ring
  have hx := Real.sin_nonneg_of_nonneg_of_le_pi h1.le hs.1.2
  have hy := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (Arc.phase (inner hd)).2
  have hq := sub_nonneg.mp (hh.symm ▸ (mul_nonneg (mul_nonneg two_pos.le hx) hy) :
    0 ≤ kernelDplus d (old d) s (old s)-kernelDminus d (old d) s (old s))
  have hw : weight 2 (old s) ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,weight_le _ (size hs.1).1⟩
  have hv : budget d (old s) ≤ k*(d/s)*kernelDminus d (old d) s (old s) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ h1,budget]
    linarith only [mul_le_mul_of_nonneg_right ht h0.le]
  have hz : (kernelDplus d (old d) s (old s)-kernelDminus d (old d) s (old s))^2 ≤
      4*s^2*d^2 := by
    rw [hh]
    have hu := mul_le_mul (Real.sin_le h1.le) (Real.sin_le h0.le) hy h1.le
    linarith only [pow_le_pow_left₀ (mul_nonneg hx hy) hu 2]
  have h := pair_bound hn hp hq hw (div_pos h0 h1).le hk ha
    (shift hd (size hs.1).1 s) hv (hz.trans (angular_charge h1 h0 hb ha hl he))
  unfold Tip.delta kernelW
  linarith only [h]

theorem medium (hd : d ∈ Zone) (hs : Regular d s) (hl : 8*d < s) (hu : s ≤ 1/100) :
    weight 2 (old s)*Tip.delta d (old d) s (old s) ≤ 37/10*(d/s) := by
  have ht : old d ≤ 135/1000*s := by linarith [(target hd).2,hd.1]
  have h1 := hs.1.1
  have he : 38/100*s^2 + (old s-old d)^2/2 ≤ kernelDminus d (old d) s (old s) := by
    have h : s-d ∈ Ioc 0 (1/100) := ⟨by linarith [hd.1],by linarith [hd.1]⟩
    have ha : 7/8*s ≤ s-d := by linarith
    unfold kernelDminus
    linarith only [Tip.cos_small h,Wedge.cosh_low (old d-old s),
      pow_le_pow_left₀ (by positivity) ha 2,sq_nonneg s]
  have hb : 72/100*s^2 ≤ kernelDminus d (old d) s (old s) := by
    have hh : 855/1000*s ≤ old s-old d := by linarith only [short ⟨h1,hu⟩,ht]
    linarith only [he,pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg s]
  have hk : 108/100*old s*s+d*s/2 ≤ 16/10*kernelDminus d (old d) s (old s) := by
    linarith only [he,sq_nonneg (old s-old d-675/1000*s),sq_nonneg s,
      mul_le_mul_of_nonneg_right ht h1.le,mul_le_mul_of_nonneg_right hl.le h1.le]
  have h := outside (a := 1/2) hd hs (by norm_num) (by norm_num) (by norm_num)
    hb (by linarith [hd.1]) hk
  linarith only [h]

theorem distant (hd : d ∈ Zone) (hs : Regular d s) (hu : 1/100 < s) :
    weight 2 (old s)*Tip.delta d (old d) s (old s) ≤ 37/10*(d/s) := by
  have hl : 10000*d ≤ s := by linarith only [hu,small hd]
  have ht : old d ≤ 1/1000*s := by linarith [(target hd).2,hd.1]
  have h1 := hs.1.1
  have he : 19/100*s^2 + (old s-old d)^2/2 ≤ kernelDminus d (old d) s (old s) := by
    have ha : 99/100*s ≤ s-d := by linarith [hd.1]
    have hb : |s-d| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith [hd.1] : 0 ≤ s-d)]
      linarith [hd.1,hs.1.2]
    have h := kernelN_ge_sq_div_five (v := 0) hb
    rw [kernelN,Real.cosh_zero] at h
    unfold kernelDminus
    linarith only [h,Wedge.cosh_low (old d-old s),
      pow_le_pow_left₀ (by positivity) ha 2,sq_nonneg s]
  have hb : 19/100*s^2 ≤ kernelDminus d (old d) s (old s) := by
    linarith only [he,sq_nonneg (old s-old d)]
  have hk : 108/100*old s*s+d*s/2 ≤ 18/10*kernelDminus d (old d) s (old s) := by
    linarith only [he,sq_nonneg (old s-old d-6/10*s),sq_nonneg s,
      mul_le_mul_of_nonneg_right ht h1.le,mul_le_mul_of_nonneg_right hl h1.le]
  have h := outside (a := 1/10) hd hs (by norm_num) (by norm_num) (by norm_num)
    hb (by linarith [hd.1]) hk
  linarith only [h]

end
end VortexM2.Corner
