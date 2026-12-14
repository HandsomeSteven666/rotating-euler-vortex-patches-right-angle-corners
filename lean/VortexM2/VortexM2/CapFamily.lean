import VortexM2.CapShift

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
/-! Renormalize the two densities to agree at the singular endpoint.
The lost mass times the worst negative value is paid for by growth of
the height factor. This comparison needs just one reference integral. -/
def density (m : ℕ) (y : ℝ) := Real.exp (-(gap m*4))*weight m y

theorem density_bounds (hm : 12 ≤ m) (hy : y ∈ Icc 0 4) :
    1/2 ≤ density m y ∧ weight 12 y - density m y ∈
      Icc 0 (gap m*(4-y)*weight 12 y) := by
  have hh : 0 ≤ gap m*(4-y) := mul_nonneg (gp hm) (sub_nonneg.mpr hy.2)
  have ht : density m y = weight 12 y * Real.exp (-(gap m*(4-y))) := by
    rw [density,shift m y,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  constructor
  · have h := Vertical.wanti (by omega : 1 ≤ m) hy.2
    have he : density m 4 = weight 12 4 := by
      rw [density,shift m 4,mul_left_comm,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
    exact weight12.1.trans (he.ge.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le))
  rw [ht]
  have hw := (Vertical.wpos 12 y).le
  constructor
  · exact sub_nonneg.mpr (mul_le_of_le_one_right hw (Real.exp_le_one_iff.mpr (by linarith)))
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(gap m*(4-y)))) hw]

theorem point (hm : 12 ≤ m) (hy : y ∈ Ioo 0 4) :
    Real.exp (-(gap m*4))*P m 4 y ≤ P 12 4 y + gap m*err y := by
  obtain ⟨hc,hn,hb⟩ := density_bounds hm (Ioo_subset_Icc_self hy)
  have hu := Ul y hy.1.le
  have h1 := mul_le_mul_of_nonneg_left (B_floor ⟨hy.1.le,hy.2⟩) hn
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hc (change_A hm)
    (mul_nonneg (by norm_num) (gp hm)) (by linarith)) hu
  have he : B (height m 4) 4 y = B (height 12 4) 4 y -
      (height m 4-height 12 4)*kernelU Real.pi y := by unfold B; ring
  rw [P,P,← mul_assoc,← density,he,err]
  linarith only [h1,h2,hb]

theorem total12 (hm : 12 ≤ m) (e : Total 12) : Total m := by
  rw [Total,twelve hm]
  rw [Total,twelve (by decide)] at e
  have hi : IntervalIntegrable (P 12 4) volume 0 4 := by
    by_contra hn
    exact e.ne (intervalIntegral.integral_undef hn)
  have hv : Continuous (fun y => Real.exp (gap m*y)) := by fun_prop
  have he : P m 4 = fun y => Real.exp (gap m*y)*P 12 4 y -
      weight m y*((height m 4-height 12 4)*kernelU Real.pi y) := by
    funext y
    rw [P,P,shift m y,B,B]
    ring
  have hq : IntervalIntegrable (P m 4) volume 0 4 := by
    rw [he]
    exact (hi.continuousOn_mul hv.continuousOn).sub
      (((weight_cont m).mul (continuous_const.mul ui)).intervalIntegrable _ _)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 4)
    (hq.const_mul (Real.exp (-(gap m*4)))) (hi.add ((ec.intervalIntegrable _ _).const_mul (gap m)))
    (fun _ hy => point hm hy)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi
    ((ec.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul] at hh
  have hv' := hh.trans_lt (add_neg_of_neg_of_nonpos e
    (mul_nonpos_of_nonneg_of_nonpos (gp hm) (E_total.trans (by norm_num))))
  exact neg_of_mul_neg_right hv' (Real.exp_pos _).le

structure Four : Prop where
  nine : Total 9
  ten : Total 10
  eleven : Total 11
  twelve : Total 12

theorem Four.all (f : Four) (hm : 9 ≤ m) : Total m := by
  rcases eq_or_lt_of_le hm with rfl|h
  · exact f.nine
  rcases eq_or_lt_of_le (show 10 ≤ m by omega) with rfl|h'
  · exact f.ten
  rcases eq_or_lt_of_le (show 11 ≤ m by omega) with rfl|h''
  · exact f.eleven
  exact total12 (by omega) f.twelve

#print axioms total12
#print axioms Four.all

end
end VortexM2.Barrier
