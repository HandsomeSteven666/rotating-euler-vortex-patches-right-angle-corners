import VortexM2.ProbeData

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Panels

theorem major_bound (flag : Bool) (hy : y ∈ Ioo (roof-cut) roof) :
    |value flag y| ≤ major roof y := by
  have hr : roof ∈ Icc 4 6 := by norm_num [roof]
  have hp : 0 ≤ y := by linarith [hy.1,cut_small,hr.1]
  have hl : Real.log (roof-y) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hy.2.le)
    (by linarith [hy.1,cut_small])
  have h0 := Real.log_nonneg (ratio_low flag hy.2)
  have hu := Real.log_le_log (zero_lt_one.trans_le (ratio_low flag hy.2)) (ratio_high flag hy.2)
  rw [Real.log_pow] at hu
  push_cast at hu
  have he := (Panels.ratio_le hr hy).2
  have hv : Real.exp y/(1+Real.exp y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : 0 ≤ shift := (by norm_num : (0:ℝ) ≤ 1195/1000).trans shifts.1
  have hn : 0 ≤ shift*(Real.exp y/(1+Real.exp y)) := mul_nonneg hs (by positivity)
  have hh := mul_le_mul_of_nonneg_left hv hs
  rw [value,abs_mul,abs_of_pos (Vertical.wpos _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (weight_le 7 hp)).trans
  rw [log_id flag hy.2,major,abs_le]
  constructor <;> linarith only [h0,hl,hu,he,hn,hh,shifts.2]

theorem close_tail (flag : Bool) :
    IntervalIntegrable (value flag) volume (roof-cut) roof ∧
      (∫ y in (roof-cut)..roof, value flag y) ≤ 1/200 := by
  obtain ⟨hi,he⟩ := major_int roof
  have hx := (sub_lt_self roof cut_pos).le
  have hm' : Measurable (value flag) := by
    unfold value Probe.price kernelU kernelN weight
    cases flag <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hp : IntervalIntegrable (value flag) volume (roof-cut) roof := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx] at hi ⊢
    refine hi.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact Probe.major_bound flag hy
  exact ⟨hp,(intervalIntegral.integral_mono_on_of_le_Ioo hx hp hi (fun _ hy =>
    (le_abs_self _).trans (Probe.major_bound flag hy))).trans he⟩

theorem full (flag : Bool) :
    IntervalIntegrable (value flag) volume 0 roof ∧
      (∫ y in (0:ℝ)..roof, value flag y) ≤ if flag then 0 else -6/5 := by
  obtain ⟨j,h⟩ := Probe.close_tail flag
  have i := inside flag roof_pos (sub_lt_self _ cut_pos)
  refine ⟨i.trans j,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  have hu : roof-cut = 40999/10000 := by norm_num [roof,cut]
  rw [hu] at h ⊢
  cases flag
  · simp only [Bool.false_eq_true,if_false]
    linarith only [flat,h]
  simp only [if_true]
  linarith only [singular,h]

#print axioms full

end
end VortexM2.Probe
