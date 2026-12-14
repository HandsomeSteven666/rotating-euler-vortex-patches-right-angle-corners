import VortexM2.TipCone

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

/-- The innermost region only costs six units of d after integration.
Using the logarithmic tangent at the dilated denominator avoids 1/s^2 here. -/
theorem inner (hm : 5 ≤ m) (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hsd : s ≤ d) (hy : InWall m s y) :
    -2+4*(Real.log s-Real.log d) ≤ weight m y * delta d t s y := by
  have h₀ := hs.1.1
  have h₁ := hd.1
  have hn : s ∈ Ioc 0 (1/100) := ⟨h₀,by linarith [tiny hd]⟩
  have hu := (error_bounds hd ht (box hy)).2 (near hn hy).2.2
  obtain ⟨hp,hp',hp''⟩ := translated (t := t) (y := y) hd hs
  have ha := (small_den hn hy).1
  let R := kernelN s y * Real.exp 1 * (d/s)^2
  have hr : 0 < R := by unfold R; positivity
  have hs' : 1 ≤ (d/s)^2 := one_le_pow₀ ((one_le_div h₀).mpr hsd)
  have he : kernelN s y + 13/10*d^2 ≤ R := by
    have h := mul_le_mul_of_nonneg_right ha (sq_nonneg (d/s))
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ h₀.ne'] at h
    unfold R
    linarith only [h, mul_le_mul_of_nonneg_left hs' hp.le,
      mul_le_mul_of_nonneg_right exp1 (mul_nonneg hp.le (sq_nonneg (d/s))),sq_nonneg d]
  have ht' : 0 ≤ t := by linarith [ht.1]
  have hpq : kernelDminus d t s y + kernelDplus d t s y ≤ 2*R := by
    linarith only [avg (s := s) (d := d) (box hy).1 ht',mul_nonneg (box hy).1 ht',he,hu]
  have hl : Real.log (kernelDminus d t s y)+Real.log (kernelDplus d t s y) ≤
      2*Real.log R := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [tangent hp' hr,tangent hp'' hr,hpq]
  have hr' : Real.log R = Real.log (kernelN s y)+1+2*(Real.log d-Real.log s) := by
    unfold R
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity),
      Real.log_exp,Real.log_pow,Real.log_div h₁.ne' h₀.ne']
    norm_num
  have hδ : -2+4*(Real.log s-Real.log d) ≤ delta d t s y := by
    unfold delta kernelW
    linarith only [hl,hr']
  have h0 : -2+4*(Real.log s-Real.log d) ≤ 0 := by
    linarith [Real.log_le_log h₀ hsd]
  have hw : 0 ≤ weight m y := (Real.exp_pos _).le
  exact (le_mul_of_le_one_left h0 (weight_box hm hy).2.1).trans
    (mul_le_mul_of_nonneg_left hδ hw)

end
end VortexM2.Tip
