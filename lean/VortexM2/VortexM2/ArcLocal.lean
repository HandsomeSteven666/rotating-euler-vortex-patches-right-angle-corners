import VortexM2.ArcBounds

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

/-- On the inner strip the singular translated term must retain its
logarithm. It gives a positive contribution after integration. -/
theorem local_N (hc : Shape c) (hs : s ∈ Ioc 0 (1/100)) :
    2*Real.log s-4/1000 ≤ Real.log (kernelN s (graph c 0 s)) := by
  have hh := hs.1
  have hn : 997/1000*s^2 ≤ kernelN s (graph c 0 s) := by
    unfold kernelN
    linarith only [Wedge.cosh_low (graph c 0 s),Tip.cos_small hs,
      pow_le_pow_left₀ (by positivity) (short hc hs) 2,sq_nonneg s]
  have hl : -(4/1000:ℝ) ≤ Real.log (997/1000) := by
    linarith only [Tip.tangent (P := 1) (R := 997/1000) (by norm_num) (by norm_num),Real.log_one]
  have h := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  linarith only [h,hl]

theorem local_cosh (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s) (hu : s ≤ 2*d) :
    Real.cosh (graph c 0 d-graph c 0 s)-1 ≤ 69/100*(s-d)^2 := by
  have hx := lip hc hs.1 (phase hd)
  have he : |s-d| ≤ d := abs_le.mpr ⟨by linarith [hs.1.1],by linarith⟩
  have hb := Tip.cosh_small ⟨abs_nonneg _,show |graph c 0 d-graph c 0 s| ≤ 1/50 by
    linarith only [hx,he,hd.2]⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [Real.cosh_abs,sq_abs] at hb
  rw [sq_abs,mul_pow,sq_abs] at h
  linarith only [h,hb,sq_nonneg (s-d)]

theorem local_P (hd : d ∈ Inner) (hs : Regular d s)
    (hh : Real.cosh (t-y)-1 ≤ 69/100*(s-d)^2) :
    Real.log (kernelDminus d t s y) ≤ 2*Real.log (s-d)+18/100 := by
  have hp := (pos (t := t) (y := y) hd hs).2.1
  have he : kernelDminus d t s y ≤ 119/100*(s-d)^2 := by
    unfold kernelDminus
    linarith only [hh,one_sub_cos_le_quad (s-d)]
  have h := Real.log_le_log hp he
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hs.2.1)),Real.log_pow] at h
  have ha : Real.log (119/100) ≤ 18/100 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 18/100) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  norm_num at h
  linarith only [ha,h]

theorem local_Q (hd : d ∈ Inner) (hs : Regular d s)
    (hh : Real.cosh (t-y)-1 ≤ 69/100*(s-d)^2) :
    Real.log (kernelDplus d t s y) ≤ Real.log 2 + 2*Real.log d +
      595/1000*(s/d)^2 - 18/100*(s/d) - 405/1000 := by
  have h0 := hd.1
  have hp := (pos (t := t) (y := y) hd hs).2.2
  have he : kernelDplus d t s y ≤ 119/100*(s^2+d^2)-36/100*s*d := by
    unfold kernelDplus
    linarith only [hh,one_sub_cos_le_quad (s+d),mul_pos hs.1.1 h0]
  have ha := Tip.tangent hp (show 0 < 2*d^2 by positivity)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at ha
  norm_num at ha
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h0)
  have h1 : d^2 * (s/d)^2 = s^2 := by rw [← mul_pow,mul_div_cancel₀ s h0.ne']
  have h2 : d^2 * (s/d) = s*d := by field_simp; ring
  linarith only [ha,he,h1,h2]

end
end VortexM2.Arc
