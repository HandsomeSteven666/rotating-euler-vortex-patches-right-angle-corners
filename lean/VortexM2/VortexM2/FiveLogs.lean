import VortexM2.FiveHeight

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem log_inv (hx : 0 < x) : 1-1/x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith only [h]

theorem lower_plus (hy : 0 ≤ y) :
    roof-y-Real.log 2 + 1/10 ≤ Real.log (Real.cosh (roof-y)+1) := by
  let v := roof-y
  have ha := Real.exp_pos v
  have hu : Real.exp v ≤ 18 := (Real.exp_le_exp.mpr (sub_le_self _ hy)).trans expM.2
  have he : Real.cosh v+1 = Real.exp v/2 * (1+1/Real.exp v)^2 := by
    rw [Real.cosh_eq,Real.exp_neg]; field_simp; ring
  have hh : 1/20 ≤ Real.log (1+1/Real.exp v) := by
    apply le_trans _ (log_inv (by positivity))
    rw [show 1-1/(1+1/Real.exp v) = 1/(1+Real.exp v) by field_simp;ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  change v - Real.log 2 + 1/10 ≤ Real.log (Real.cosh v+1)
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_div ha.ne' (by norm_num),
    Real.log_exp,Real.log_pow]
  push_cast
  linarith only [hh]

theorem lower_minus (hy : y ≤ level) :
    roof-y-Real.log 2 - 43/100 ≤ Real.log (Real.cosh (roof-y)-1) := by
  let v := roof-y
  have ha := Real.exp_pos v
  have hu : 57/10 ≤ Real.exp v := expG.1.trans (Real.exp_le_exp.mpr (sub_le_sub_left hy _))
  have hx : 0 < Real.exp v-1 := by linarith
  have hp : 0 < 1-1/Real.exp v := sub_pos.mpr ((div_lt_one ha).mpr (by linarith))
  have he : Real.cosh v-1 = Real.exp v/2 * (1-1/Real.exp v)^2 := by
    rw [Real.cosh_eq,Real.exp_neg]; field_simp; ring
  have hh : -43/200 ≤ Real.log (1-1/Real.exp v) := by
    apply le_trans _ (log_inv hp)
    rw [show 1-1/(1-1/Real.exp v) = -1/(Real.exp v-1) by field_simp,
      le_div_iff₀ hx]
    linarith
  change v - Real.log 2 - 43/100 ≤ Real.log (Real.cosh v-1)
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_div ha.ne' (by norm_num),
    Real.log_exp,Real.log_pow]
  push_cast
  linarith only [hh]

end
end VortexM2.Five
