import VortexM2.TipSize

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

/-- Error in the average of the two translated denominators. -/
def err (d t y : ℝ) := Real.cosh y*(Real.cosh t-1)+(1-Real.cos d)
def delta (d t s y : ℝ) := kernelW d t s y - 2*t

theorem error_bounds (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hy : y ∈ Icc 0 (8/5)) :
    err d t y ≤ 9*d^2 ∧ (y ≤ 1/50 → err d t y ≤ 13/10*d^2) := by
  have ht' : t ∈ Icc 0 (1/50) :=
    ⟨by linarith [hd.1,ht.1],by linarith [tiny hd,ht.2]⟩
  have ht2 : Real.cosh t - 1 ≤ 501/1000*((63/50)*d)^2 :=
    (cosh_small ht').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht'.1 ht.2 2) (by norm_num))
  have hc : Real.cosh y ≤ 9 := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (by linarith [hy.2] : y ≤ 1+1)
    rw [Real.exp_add] at h
    linarith only [h,mul_self_le_mul_self (Real.exp_pos _).le Wall.exp_one,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1)]
  have h0 := sub_nonneg.mpr (Real.one_le_cosh t)
  unfold err
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc h0,ht2,one_sub_cos_le_quad d,sq_nonneg d]
  intro h
  have hc' : Real.cosh y ≤ 1001/1000 := by
    linarith only [cosh_small ⟨hy.1,h⟩,pow_le_pow_left₀ hy.1 h 2]
  linarith only [mul_le_mul_of_nonneg_right hc' h0,ht2,one_sub_cos_le_quad d,sq_nonneg d]

theorem avg (hy : 0 ≤ y) (ht : 0 ≤ t) :
    kernelDminus d t s y + kernelDplus d t s y ≤
      2*(kernelN s y + err d t y - y*t) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sinh x := by
    linarith only [Flow.hyper hx,pow_nonneg hx 3]
  unfold kernelDminus kernelDplus kernelN err
  rw [Real.cosh_sub,Real.cos_add,Real.cos_sub]
  linarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one s))
    (sub_nonneg.mpr (Real.cos_le_one d)),mul_le_mul (h t ht) (h y hy) hy (ht.trans (h t ht))]

theorem tangent {P R : ℝ} (hp : 0 < P) (hr : 0 < R) :
    R * (Real.log P-Real.log R) ≤ P-R := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp hr)
  rw [Real.log_div hp.ne' hr.ne',le_sub_iff_add_le,le_div_iff₀ hr] at h
  linarith only [h]

theorem translated (hd : d ∈ Cell.Tiny) (hs : Regular d s) :
    0 < kernelN s y ∧ 0 < kernelDminus d t s y ∧ 0 < kernelDplus d t s y := by
  obtain ⟨h,h',h''⟩ := regular_cos_angles ⟨hd.1.le,(Cell.tiny_phase hd).2⟩ hs.1 hs.2.1 hs.2.2
  exact ⟨sub_pos.mpr (h.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (h'.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (h''.trans_le (Real.one_le_cosh _))⟩

theorem step (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hy : 0 ≤ y) :
    2*y*t-2*err d t y ≤ kernelN s y * delta d t s y := by
  obtain ⟨h,h',h''⟩ := translated (t := t) (y := y) hd hs
  unfold delta kernelW
  linarith only [tangent h' h,tangent h'' h,
    avg (s := s) (d := d) hy (show 0 ≤ t by linarith [hd.1,ht.1])]

end
end VortexM2.Tip
