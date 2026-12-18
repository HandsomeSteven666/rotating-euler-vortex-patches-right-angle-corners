import VortexM2.PrismRest

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

/-- The reflected angular denominator stays away from both periodic poles. -/
theorem floor (hs : s ∈ Ioc 0 Real.pi) (hr : |r| ≤ s/2) (x : ℝ) :
    s^2 ≤ 20*kernelN (s+r) x := by
  have hp : Real.pi^2 ≤ 10 := by
    nlinarith only [Real.pi_pos,Real.pi_lt_d2]
  have hc : 1/5 ≤ 2/Real.pi^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hp]
  have h (a : ℝ) (ha : s/2 ≤ a) (hb : a ≤ Real.pi) : s^2 ≤ 20*kernelN a x := by
    have he := half_pos hs.1
    have hm := kernelN_angular_minorant (y:=x)
      (show |a| ≤ Real.pi by rw [abs_of_pos (he.trans_le ha)];exact hb)
    linarith only [hm,mul_le_mul hc (pow_le_pow_left₀ he.le ha 2)
      (sq_nonneg _) (by positivity)]
  rw [abs_le] at hr
  rcases le_total (s+r) Real.pi with he|he
  · exact h _ (by linarith only [hr.1]) he
  have hv := h (2*Real.pi-(s+r)) (by linarith only [hs.2,hr.2]) (by linarith only [he])
  simpa only [kernelN,Real.cos_two_pi_sub] using hv

/-- Exact squared gradient identity, with no assumption on the height. -/
theorem gradient (hs : s ∈ Ioc 0 Real.pi) (ha : s^2 ≤ 20*kernelN a x) :
    s^2*((Real.sinh x)^2+(Real.sin a)^2) ≤ 50*(kernelN a x)^2 := by
  have hp : s^2 ≤ 10 :=
    (pow_le_pow_left₀ hs.1.le hs.2 2).trans (by nlinarith only [Real.pi_pos,Real.pi_lt_d2])
  have hn : 0 ≤ kernelN a x := by linarith only [sq_nonneg s,ha]
  have he : (Real.sinh x)^2+(Real.sin a)^2 = kernelN a x*(kernelN a x+2*Real.cos a) := by
    rw [Real.sinh_sq,Real.sin_sq,kernelN]
    ring
  rw [he]
  have hu : s^2*(kernelN a x+2*Real.cos a) ≤ 50*kernelN a x := by
    linarith only [mul_le_mul_of_nonneg_right hp hn,ha,
      mul_le_mul_of_nonneg_left (Real.cos_le_one a) (sq_nonneg s)]
  linarith only [mul_le_mul_of_nonneg_left hu hn]

theorem direction (hs : 0 < s) (ht : 0 ≤ t) (hz : 0 < z)
    (hg : s^2*(u^2+v^2) ≤ 50*z^2) (hy : |y| ≤ 2*t) (hr : |r| ≤ t) :
    |(u*(-y)-(-v)*r)/z| ≤ 16*t/s := by
  have hm : y^2+r^2 ≤ 5*t^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at h1 h2
    linarith only [h1,h2]
  have hc : (u*(-y)-(-v)*r)^2 ≤ (u^2+v^2)*(y^2+r^2) := by
    linarith only [sq_nonneg (u*r+v*y)]
  rw [abs_div,abs_of_pos hz,div_le_div_iff₀ hz hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  have hh := mul_le_mul hg hm (by positivity) (by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg s),
    mul_nonneg (sq_nonneg t) (sq_nonneg z)]

end
end VortexM2.Offset
