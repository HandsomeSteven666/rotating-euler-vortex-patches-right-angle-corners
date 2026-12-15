import VortexM2.SixFront

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def midSum (c B D R : ℝ) := B - (1+c)*D - c^2*R

def endSum (k x A B C D R S : ℝ) := x^2*A+(1-x^2)*B+x*(1-x)*C -
  (1-x)*D+k*x*R-3/10*Q k x*S

theorem bridge (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (h : d ≤ s)
    (hc : 0 ≤ Real.cos s) (hy : 0 < y) :
    raw d s y ≤ midSum (Real.cos s) (calm y) (mark y) (wave y) := by
  have he := mul_le_mul_of_nonneg_right (Real.cos_le_cos_of_nonneg_of_le_pi hd.1 hs.1.2 h)
    (mul_nonneg hc (show 0 ≤ wave y from (sec_pos _).le))
  have hb := Real.log_le_log (Real.cosh_pos (roof-y)) (le_add_of_nonneg_right hc)
  rw [raw,midSum,calm]
  linear_combination first_order hd hs y + he + hb + shift_gain hy s

theorem back (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (hc : Real.cos s ≤ 0) (hy : y ∈ Ioo 0 roof) :
    raw d s y ≤ endSum (Real.cos d) (-Real.cos s) (price true y) (calm y)
      (crest y) (mark y) (wave y) (bend y) := by
  have he := denominator (sub_pos.mpr hy.2) (show -Real.cos s ∈ Icc 0 1 from
    ⟨neg_nonneg.mpr hc,(neg_unit _).2⟩)
  simp only [sub_neg_eq_add] at he
  simp only [raw,endSum,price,if_true,calm,crest]
  linear_combination paired hd hs y + he + shift_gain hy.1 s

end
end VortexM2.Six
