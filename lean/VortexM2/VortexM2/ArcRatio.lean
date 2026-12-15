import VortexM2.ArcGap

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem height_cost (hc : Shape c) (hd : d ∈ Inner) :
    Real.cosh (graph c 0 d)-1 ≤ 641/1000*d^2 := by
  have h0 := hd.1
  have hu := (target hc hd).2
  have hy := (box hc (phase hd)).1
  have h := Tip.cosh_small ⟨hy,show graph c 0 d ≤ 1/50 by linarith only [hu,hd.2]⟩
  linarith only [h,pow_le_pow_left₀ hy hu 2,sq_nonneg d]

theorem cost (hc : Shape c) (hd : d ∈ Inner) {M : ℝ} (ha : 0 ≤ M)
    (hy : Real.cosh y ≤ M) :
    Tip.err d (graph c 0 d) y ≤ (M*(641/1000)+1/2)*d^2 := by
  unfold Tip.err
  linarith only [one_sub_cos_le_quad d,mul_le_mul_of_nonneg_right hy
    (sub_nonneg.mpr (Real.one_le_cosh (graph c 0 d))),
    mul_le_mul_of_nonneg_left (height_cost hc hd) ha]

theorem leading {k : ℝ} (hc : Shape c) (hd : d ∈ Inner) (hs : 0 < s) (hy : 0 ≤ y)
    (hr : k*kernelN s y ≤ 1996/1000*y*s) :
    kernelN s y * (k*d/s) ≤ 2*y*graph c 0 d := by
  rw [← mul_div_assoc,div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hr hd.1.le,
    mul_le_mul_of_nonneg_left (target hc hd).1 (mul_nonneg hy hs.le)]

theorem narrow (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) (hu : s ≤ 3/10) :
    87/100*s ≤ graph c 0 s ∧ Real.cosh (graph c 0 s) ≤ 106/100 ∧
    194/100*kernelN s (graph c 0 s) ≤ 1996/1000*graph c 0 s*s := by
  have hp := hs.1
  obtain ⟨hy,_,_,ht⟩ := box hc hs
  have ha : 87/100*s ≤ graph c 0 s := by
    have h := Wall.qfrac hp.le (r := 95/100) (by linarith [Real.pi_gt_three])
    linarith only [h,(span hc hs).1,hp]
  have hh : (graph c 0 s)^2 ≤ (34/100:ℝ)^2 :=
    pow_le_pow_left₀ hy (by linarith) 2
  have hb : Real.cosh (graph c 0 s)-1 ≤ 516/1000*(graph c 0 s)^2 := by
    linarith only [Tip.cosh_sq hy,mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr (Real.one_le_cosh (graph c 0 s))),sq_nonneg (graph c 0 s)]
  refine ⟨ha,by linarith only [hb,hh],?_⟩
  unfold kernelN
  linarith only [hb,one_sub_cos_le_quad s,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right ht hp.le,mul_le_mul_of_nonneg_right ha hp.le,sq_nonneg s]

theorem sin_bound (hs : 0 < s) (hu : s ≤ 3/10) :
    985/1000*s ≤ Real.sin s := by
  linarith only [sin_cubic_lower hs.le,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs.le hu 2) hs.le]

theorem sin_product (hd : d ∈ Inner) (hs : 0 < s) (hu : s ≤ 3/10) :
    96/100*s^2*d^2 ≤ (Real.sin s*Real.sin d)^2 := by
  have h0 := hd.1
  have hd' : 999/1000*d ≤ Real.sin d := by
    linarith only [sin_cubic_lower h0.le,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h0.le hd.2 2) h0.le,h0]
  have h := mul_le_mul (sin_bound hs hu) hd' (by positivity)
    ((show 0 ≤ 985/1000*s by positivity).trans (sin_bound hs hu))
  linarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (s*d)]

end
end VortexM2.Arc
