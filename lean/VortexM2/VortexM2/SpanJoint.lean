import VortexM2.AxisCloseLog

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem joint_algebra {M k : ℝ}
    (hp : 0 ≤ a) (hq : 0 ≤ b)
    (ha : a ≤ 9/8*M^2-7/8*k) (hb : b ≤ 9/8*M^2+9/8*k) :
    a*b ≤ 3/2*(95/100)^2*M^4 := by
  have he := mul_le_mul ha hb hq (hp.trans ha)
  linarith only [he,sq_nonneg (7*k-M^2),sq_nonneg k,pow_nonneg (sq_nonneg M) 2]

theorem joint (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) :
    kernelDminus d t s y * kernelDplus d t s y ≤ 3/2*(95/100)^2*(max s d)^4 := by
  have hc := close h g hs hx hy
  have hp := h.arg.1
  have hu := h.arg.2
  have h0 := g.angle.1
  have hh : 99/100*s ≤ y := g.short (by linarith)
  have hty : (t-y)^2 ≤ (11/10)^2*(s^2+d^2) - 196/100*(s*d) := by
    have ht : t ≤ 11/10*d := by linarith only [h.ht.2,hp]
    linarith only [mul_le_mul hh h.ht.1 (by positivity) g.pos,
      pow_le_pow_left₀ g.pos hy 2,pow_le_pow_left₀ h.pos ht 2,mul_pos h0 hp]
  have hh' : s^2 + d^2 ≤ (max s d)^2 + s*d := by
    rcases le_total s d with hl|hl
    · rw [max_eq_right hl]
      linarith only [mul_le_mul_of_nonneg_left hl h0.le]
    rw [max_eq_left hl]
    linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  have he : |t-y| ≤ 1/50 := abs_le.mpr
    ⟨by linarith only [hx,h.pos,hy,hu],by linarith only [g.pos,h.ht.2,hu]⟩
  have hv := Tip.cosh_small ⟨abs_nonneg _,he⟩
  rw [sq_abs,Real.cosh_abs] at hv
  have hz : Real.cosh (t-y) - 1 + (s^2+d^2)/2 ≤ 9/8*(max s d)^2 + 1/8*(s*d) := by
    linarith only [hv,hty,hh',sq_nonneg (max s d),mul_pos h0 hp]
  refine joint_algebra (k:=s*d) ((show 0 ≤ 49/100*(s-d)^2 by positivity).trans hc.dm.1)
    ((show 0 ≤ 49/100*(s+d)^2 by positivity).trans hc.dp.1) ?_ ?_
  · rw [kernelDminus]
    linarith only [hz,one_sub_cos_le_quad (s-d)]
  rw [kernelDplus]
  linarith only [hz,one_sub_cos_le_quad (s+d)]

end
end VortexM2.Span
