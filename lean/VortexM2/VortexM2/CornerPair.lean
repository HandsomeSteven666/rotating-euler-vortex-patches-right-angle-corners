import VortexM2.CornerLoss

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem pair_bound {D P Q w r k b a : ℝ}
    (hn : 0 < D) (hp : 0 < P) (h : P ≤ Q) (hw : w ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (he : w*(D - (P+Q)/2) ≤ b) (hb : b ≤ k*r*P)
    (hz : (Q-P)^2 ≤ 2*a*r*P^2) :
    w*(2*Real.log D-Real.log P-Real.log Q) ≤ (2*k+a)*r := by
  have hq := hp.trans_le h
  have ht := Tip.tangent hn hp
  have hu := Tip.tangent hn hq
  have h1 : P*Q*(2*Real.log D-Real.log P-Real.log Q) ≤
      (D-(P+Q)/2)*(P+Q) + (Q-P)^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right ht hq.le,mul_le_mul_of_nonneg_right hu hp.le]
  have h2 : P^2 ≤ P*Q := by rw [sq]; exact mul_le_mul_of_nonneg_left h hp.le
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  linarith only [mul_le_mul_of_nonneg_left h1 hw.1,
    mul_le_mul_of_nonneg_right (he.trans hb) (add_pos hp hq).le,
    mul_le_mul_of_nonneg_right hw.2 (sq_nonneg (Q-P)),hz,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (add_nonneg hk ha) hr)]

theorem angular_charge {P a b : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : b*s^2 ≤ P)
    (he : 2*d ≤ a*b^2*s) :
    4*s^2*d^2 ≤ 2*a*(d/s)*P^2 := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (mul_nonneg ha hd.le),mul_le_mul_of_nonneg_right he
      (show 0 ≤ s^3*d by positivity)]

end
end VortexM2.Corner
