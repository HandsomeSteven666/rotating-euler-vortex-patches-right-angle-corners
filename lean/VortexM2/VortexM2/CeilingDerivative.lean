import VortexM2.CeilingWeight

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem rate_den (hs : s ∈ Ioc 0 Real.pi) (z : ℝ) : 0 < kernelN s z := by
  have hu := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from
    ⟨le_rfl,Real.pi_pos.le⟩) ⟨hs.1.le,hs.2⟩ hs.1
  rw [Real.cos_zero] at hu
  exact sub_pos.mpr (hu.trans_le (Real.one_le_cosh _))

theorem rate_bound (hs : s ∈ Ioc 0 Real.pi) (z : ℝ) :
    s*Real.sinh z ≤ (1+s^2/3)*kernelN s z := by
  have hn := rate_den hs z
  rcases le_or_gt (Real.sinh z) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hs.1.le h).trans (by positivity)
  rcases le_or_gt s (Real.pi/2) with he|he
  · have ha : Real.sin s*Real.sinh z ≤ kernelN s z := by
      have ha' : (Real.sin s*Real.sinh z)^2 ≤ (kernelN s z)^2 := by
        unfold kernelN
        rw [mul_pow,Real.sin_sq,Real.sinh_sq]
        linarith only [sq_nonneg (Real.cosh z*Real.cos s-1)]
      exact le_of_sq_le_sq ha' hn.le
    have hb : s ≤ (1+s^2/3)*Real.sin s := by
      have hu : s^2 ≤ 3 := by
        linarith only [pow_le_pow_left₀ hs.1.le (he.trans (by linarith [Real.pi_lt_d2] :
          Real.pi/2 ≤ 8/5)) 2]
      linarith only [mul_le_mul_of_nonneg_left (sin_cubic_lower hs.1.le)
        (by positivity : 0 ≤ 1+s^2/3),mul_le_mul_of_nonneg_right hu (pow_nonneg hs.1.le 3)]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+s^2/3),
      mul_le_mul_of_nonneg_right hb h.le]
  have hc : Real.cos s ≤ 0 := by
    have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hs.2 he.le
    rwa [Real.cos_pi_div_two] at hc'
  have hl : Real.sinh z ≤ kernelN s z := by
    rw [kernelN,Real.cosh_eq,Real.sinh_eq]
    linarith only [hc,Real.exp_pos (-z)]
  exact mul_le_mul (by linarith [sq_nonneg (s-3/2)]) hl h.le (by positivity)

theorem vertical_step (hs : s ∈ Ioc 0 Real.pi) (ht : 0 ≤ t) (y : ℝ) :
    s*(t + Real.log (kernelN s y) - Real.log (kernelN s (t-y))) ≤ t*massPrice s := by
  have hh := Edge.growth (f := fun z => s*Real.log (kernelN s z))
    (g := fun z => (1+s^2/3)*z) (show y-t ≤ y by linarith) (by
    intro z _
    have hp := rate_den hs z
    refine ⟨_,_,(((Real.hasDerivAt_cosh z).sub_const (Real.cos s)).log hp.ne').const_mul s,
      (hasDerivAt_id' z).const_mul _,?_⟩
    change s*(Real.sinh z/kernelN s z) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_one]
    exact rate_bound hs z)
  rw [show kernelN s (t-y) = kernelN s (y-t) by
    rw [kernelN,kernelN,← neg_sub y,Real.cosh_neg]]
  unfold massPrice
  linarith only [hh]

end
end VortexM2.Ceiling
