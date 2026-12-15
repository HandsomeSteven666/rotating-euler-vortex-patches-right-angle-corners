import VortexM2.PoleSincPoly

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem factor_mono (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 2) : sinFactor b ≤ sinFactor a := by
  have h := pow_le_pow_left₀ ha hb 2
  have hi : a^2+b^2 ≤ 8 := by linarith only [h,pow_le_pow_left₀ (ha.trans hb) hc 2]
  unfold sinFactor
  linarith only [h,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h),pow_le_pow_left₀ ha hb 6]

theorem factor_pos (ha : 0 ≤ a) (hb : a ≤ 2) : 0 ≤ sinFactor a := by
  exact le_trans (by norm_num [sinFactor] : 0 ≤ sinFactor 2) (factor_mono ha hb le_rfl)

theorem sec_pos (x : ℝ) : 0 ≤ sec x := by unfold sec; positivity

theorem sinc_pos (hx : x ∈ Icc 0 (11/10)) :
    Real.pi^2/2*x^2 ≤ sec x*gap (Real.pi*x) := by
  have h0 := hx.1
  have hp : 0 ≤ Real.pi*x/2 := by positivity
  have he : Real.pi*x/2 ≤ 31416/20000*x := by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le h0]
  have hb : 31416/20000*x ≤ 2 := by linarith [hx.2]
  have h := mul_le_mul_of_nonneg_left (factor_mono hp he hb) hp
  have ht := h.trans (sin7 hp)
  have hu := pow_le_pow_left₀ (mul_nonneg hp
    (factor_pos (le_trans hp he) hb)) ht 2
  rw [gap_eq]
  linarith only [mul_le_mul_of_nonneg_left hu (sec_pos x),
    mul_le_mul_of_nonneg_left (sine_poly hx) (sq_nonneg (Real.pi*x/2))]

theorem sinc (hx : |x| ≤ 11/10) : Real.pi^2/2*x^2 ≤ sec x*gap (Real.pi*x) := by
  rcases le_total 0 x with h|h
  · exact sinc_pos ⟨h,(le_abs_self _).trans hx⟩
  have hh := sinc_pos (x := -x) ⟨by linarith,(neg_le_abs _).trans hx⟩
  rw [neg_sq,gap,mul_neg,Real.cos_neg,show sec (-x) = sec x by unfold sec; ring] at hh
  exact hh

end
end VortexM2.Pole
