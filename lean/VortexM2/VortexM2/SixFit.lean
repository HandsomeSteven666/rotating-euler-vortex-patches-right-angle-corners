import VortexM2.SixHyperbolic
import VortexM2.SixLower
import VortexM2.SixUpper
import VortexM2.SixEnd
import VortexM2.SixMass
import VortexM2.SixSquare

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem coord_pos (y : ℝ) : 0 < (1-coord y)^3 := by rw [← e_coord]; positivity

theorem ratio_compare (ha : a ≤ b) (hb : 0 ≤ b) (hc : 0 < c)
    (hz : c ≤ z) : a/z ≤ b/c := by
  rw [div_le_div_iff₀ (hc.trans_le hz) hc]
  exact mul_le_mul ha hz hc.le hb

theorem fitted (hy : y ∈ Icc 0 roof) :
    qLower (coord y) ≤ wave y ∧ wave y ≤ qUpper (coord y) ∧
    qSquare (coord y) ≤ bend y := by
  have hx := coord_ok hy
  have hp := coord_pos y
  have hl : 896/100*(1-coord y)^3/(1+201/10*((1-coord y)^3)^2) ≤ wave y := by
    rw [wave,sec_id]
    exact ratio_compare (mul_le_mul_of_nonneg_right (by linarith only [expT.1]) hp.le)
      (by positivity) (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right expT2.2 (sq_nonneg _)) _)
  have hu : wave y ≤ 8964/1000*(1-coord y)^3/(1+2008/100*((1-coord y)^3)^2) := by
    rw [wave,sec_id]
    exact ratio_compare (mul_le_mul_of_nonneg_right (by linarith only [expT.2]) hp.le)
      (by positivity) (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right expT2.1 (sq_nonneg _)) _)
  refine ⟨((le_div_iff₀ (by positivity)).mpr (verifyLower hx)).trans hl,
    hu.trans ((div_le_iff₀ (by positivity)).mpr (verifyUpper hx)),?_⟩
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hl 2)
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact verifySquare hx

theorem crest_upper (hy : y ∈ Icc 0 roof) : crest y ≤ qEnd (coord y) := by
  have hx := coord_ok hy
  have hp := coord_pos y
  rw [crest,show sec (roof-y) = sec (y-roof) by
    unfold sec; rw [← Real.cosh_neg (roof-y),neg_sub],sec_id]
  have h : 60*(1-coord y)^3/(1+897*((1-coord y)^3)^2) ≤ qEnd (coord y) :=
    (div_le_iff₀ (by positivity)).mpr (verifyEnd hx)
  apply le_trans _ h
  exact ratio_compare (mul_le_mul_of_nonneg_right (by linarith only [expR.2]) hp.le)
    (by positivity) (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_right expR2.1 (sq_nonneg _)) _)

theorem mark_lower (hy : y ∈ Icc 0 roof) : qMass (coord y) ≤ mark y := by
  have hx := coord_ok hy
  have hp := coord_pos y
  have hn : 0 ≤ 1-(1-coord y)^3 := sub_nonneg.mpr (by
    rw [← e_coord];exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1))
  rw [mark_id,le_div_iff₀ (by positivity)]
  apply (verifyMass hx).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [shifts.1] : 1706/1000 ≤ 2*shift) hp.le) hn

end
end VortexM2.Six
