import VortexM2.SixData

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}


open Panels

theorem near_ratio (hM : M ∈ Icc 3 6) (hy : y ∈ Ioo (M-cut) M) :
    Real.log (Panels.ratio M y) ∈ Icc 0 (8-Real.log (M-y)) := by
  have ht : 0 < M-y := sub_pos.mpr hy.2
  have hu : M-y ≤ 1 := by linarith [hy.1,cut_small]
  have he := Real.add_one_le_exp (M-y)
  have hp : 0 < Real.exp (M-y)-1 := by linarith
  have h : 1 ≤ Real.exp (M-y)/(Real.exp (M-y)-1) :=
    (one_le_div hp).mpr (by linarith)
  have h' : Real.exp (M-y)/(Real.exp (M-y)-1) ≤ 2/(M-y) := by
    have ht' : 1/(Real.exp (M-y)-1) ≤ 1/(M-y) :=
      one_div_le_one_div_of_le ht (by linarith)
    rw [show Real.exp (M-y)/(Real.exp (M-y)-1) =
        1+1/(Real.exp (M-y)-1) by field_simp]
    exact (add_le_add_left ht' 1).trans (by field_simp; exact div_le_div_of_nonneg_right (by linarith) ht.le)
  have hv := Real.exp_le_exp.mpr hy.2.le
  have hw : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr (by linarith [hM.1])
  refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le (show 1 ≤ 1+Real.exp y by linarith [Real.exp_pos y]) h),?_⟩
  have hh : Panels.ratio M y ≤ 2*Real.exp M*(2/(M-y)) :=
    mul_le_mul (by linarith : 1+Real.exp y ≤ 2*Real.exp M) h' (by positivity) (by positivity)
  have hh' := Real.log_le_log (rp hy.2) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num) ht.ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hh'
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),hM.2]

theorem major_bound (flag : Bool) (hy : y ∈ Ioo (roof-cut) roof) :
    |value flag y| ≤ major roof y := by
  have hr : roof ∈ Icc 3 6 := by norm_num [roof]
  have hp : 0 ≤ y := by linarith [hy.1,cut_small,hr.1]
  have hl : Real.log (roof-y) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hy.2.le)
    (by linarith [hy.1,cut_small])
  have h0 := Real.log_nonneg (ratio_low flag hy.2)
  have hu := Real.log_le_log (zero_lt_one.trans_le (ratio_low flag hy.2)) (ratio_high flag hy.2)
  rw [Real.log_pow] at hu
  push_cast at hu
  have he := (near_ratio hr hy).2
  have hv : Real.exp y/(1+Real.exp y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : 0 ≤ shift := (by norm_num : (0:ℝ) ≤ 8536/10000).trans shifts.1
  have hn : 0 ≤ shift*(Real.exp y/(1+Real.exp y)) := mul_nonneg hs (by positivity)
  have hh := mul_le_mul_of_nonneg_left hv hs
  rw [value,abs_mul,abs_of_pos (Vertical.wpos _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (weight_le 6 hp)).trans
  rw [log_id flag hy.2,major,abs_le]
  constructor <;> linarith only [h0,hl,hu,he,hn,hh,shifts.2]

theorem close_tail (flag : Bool) :
    IntervalIntegrable (value flag) volume (roof-cut) roof ∧
      (∫ y in (roof-cut)..roof, value flag y) ≤ 1/200 := by
  obtain ⟨hi,he⟩ := major_int roof
  have hx := (sub_lt_self roof cut_pos).le
  have hm' : Measurable (value flag) := by
    unfold value Six.price kernelU kernelN weight
    cases flag <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hp : IntervalIntegrable (value flag) volume (roof-cut) roof := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx] at hi ⊢
    refine hi.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact Six.major_bound flag hy
  exact ⟨hp,(intervalIntegral.integral_mono_on_of_le_Ioo hx hp hi (fun _ hy =>
    (le_abs_self _).trans (Six.major_bound flag hy))).trans he⟩

theorem full (flag : Bool) :
    IntervalIntegrable (value flag) volume 0 roof ∧
      (∫ y in (0:ℝ)..roof, value flag y) ≤ if flag then 65/100 else -7/10 := by
  obtain ⟨j,h⟩ := Six.close_tail flag
  have i := inside flag roof_pos (sub_lt_self _ cut_pos)
  refine ⟨i.trans j,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  have hu : roof-cut = 33999/10000 := by norm_num [roof,cut]
  rw [hu] at h ⊢
  cases flag
  · simp only [Bool.false_eq_true,if_false]
    linarith only [flat,h]
  simp only [if_true]
  linarith only [singular,h]

#print axioms full

end
end VortexM2.Six
