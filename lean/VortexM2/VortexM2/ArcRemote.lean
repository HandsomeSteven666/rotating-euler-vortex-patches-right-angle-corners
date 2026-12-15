import VortexM2.ArcRatio

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem cosh_wide (hy : y ∈ Icc 0 (9/5)) :
    Real.cosh y-1 ≤ 4/5*y^2 := by
  have ht : (y/2)^2 ≤ (9/10:ℝ)^2 :=
    pow_le_pow_left₀ (div_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 2)) (by linarith [hy.2]) _
  have ha : Real.cosh (y/2)-1 ≤ 63/100*(y/2)^2 := by
    linarith only [Tip.cosh_sq (div_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (Real.one_le_cosh (y/2))),sq_nonneg y]
  have hb : Real.cosh (y/2)+1 ≤ 252/100 := by linarith
  have he : Real.cosh y = 2*Real.cosh (y/2)^2-1 := by
    have h := Real.cosh_two_mul (y/2)
    rw [mul_div_cancel₀ y (two_ne_zero' ℝ)] at h
    linarith only [h,Real.cosh_sq_sub_sinh_sq (y/2)]
  linarith only [he,mul_le_mul ha hb (by linarith [Real.one_le_cosh (y/2)])
    (by positivity),sq_nonneg y]

theorem wide (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    Real.cosh (graph c 0 s) ≤ 18/5 ∧
    135/100*kernelN s (graph c 0 s) ≤ 1996/1000*graph c 0 s*s := by
  obtain ⟨hy,ht,hl,hu⟩ := box hc hs
  have hb := cosh_wide ⟨hy,ht⟩
  refine ⟨by linarith only [hb,pow_le_pow_left₀ hy ht 2],?_⟩
  unfold kernelN
  linarith only [hb,one_sub_cos_le_quad s,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hu hs.1.le,mul_le_mul_of_nonneg_right hl hs.1.le,sq_nonneg s]

theorem far_raw (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s) (hl : 3/10 < s) :
    133/100*d/s ≤ Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  obtain ⟨hn,hp,hq⟩ := pos (t := graph c 0 d) (y := graph c 0 s) hd hs
  have hy := (box hc hs.1).1
  have ht := (box hc (phase hd)).1
  have h0 := hd.1
  have h1 := hs.1.1
  obtain ⟨ha,hr⟩ := wide hc hs.1
  have he : Tip.err d (graph c 0 d) (graph c 0 s) ≤ 3*d^2 := by
    linarith only [cost hc hd (by norm_num) ha,sq_nonneg d]
  have hN := Wedge.angular (show |s| ≤ Real.pi by rw [abs_of_pos h1]; exact hs.1.2) (graph c 0 s)
  have h' : 2*Tip.err d (graph c 0 d) (graph c 0 s) ≤ kernelN s (graph c 0 s)*(2/100*d/s) := by
    rw [← mul_div_assoc,le_div_iff₀ h1]
    have e : 2400*d ≤ s := by linarith [hd.2]
    linarith only [mul_le_mul_of_nonneg_right he h1.le,
      mul_le_mul_of_nonneg_right hN h0.le,mul_le_mul_of_nonneg_right e (mul_nonneg h0.le h1.le)]
  have h := leading hc hd h1 hy hr
  apply le_of_mul_le_mul_left _ hn
  rw [mul_div_assoc] at h h' ⊢
  unfold Tip.delta kernelW
  linarith only [Tip.tangent hp hn,Tip.tangent hq hn,Tip.avg (s := s) (d := d) hy ht,h,h']

end
end VortexM2.Arc
