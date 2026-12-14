import VortexM2.PanelTail

open Set MeasureTheory
namespace VortexM2.Panels
open Sector Barrier Band
noncomputable section
variable {m : ℕ} {M A x y u v : ℝ}
theorem major_int (M : ℝ) :
    IntervalIntegrable (major M) volume (M-cut) M ∧
      (∫ y in (M-cut)..M, major M y) ≤ 1/200 := by
  have hl : IntervalIntegrable (fun y => Real.log (M-y)) volume (M-cut) M := by
    simpa only [sub_zero] using
      ((intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := cut)).comp_sub_left M).symm
  have hc : IntervalIntegrable (fun _ => (16:ℝ)) volume (M-cut) M :=
    continuous_const.intervalIntegrable _ _
  refine ⟨hc.sub (hl.const_mul _),?_⟩
  unfold major
  rw [intervalIntegral.integral_sub hc (hl.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_sub_cancel,integral_log]
  have h := log_cut
  unfold cut at *
  linarith only [h]

theorem close_tail (hm : 1 ≤ m) (hM : M ∈ Icc 4 6) :
    IntervalIntegrable (P m M) volume (M-cut) M ∧
      (∫ y in (M-cut)..M, P m M y) ≤ 1/200 := by
  obtain ⟨hi,he⟩ := major_int M
  have hx := (sub_lt_self M cut_pos).le
  have hm' : Measurable (P m M) := by
    unfold P B kernelU kernelN weight
    fun_prop
  have hp : IntervalIntegrable (P m M) volume (M-cut) M := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx] at hi ⊢
    refine hi.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact major_bound hm hM hy
  exact ⟨hp,(intervalIntegral.integral_mono_on_of_le_Ioo hx hp hi (fun _ hy =>
    (le_abs_self _).trans (major_bound hm hM hy))).trans he⟩

theorem total {p : Node} {ps : List Node} {r a : ℚ} (hm : 9 ≤ m)
    (hr : capFor m = (r:ℝ)) (e : check m r a p ps = true) : Total m := by
  have hM : capFor m ∈ Icc 4 6 := ⟨(caps hm).1,by linarith [(caps hm).2]⟩
  have hm' : 1 ≤ m := by omega
  obtain ⟨hi,hu⟩ := close_tail hm' hM
  have hl := checked hm' e
  rw [← hr] at hl
  rw [Barrier.Total,← intervalIntegral.integral_add_adjacent_intervals
    (before m (by linarith [hM.1] : 0 < capFor m) (sub_lt_self _ cut_pos)) hi]
  linarith only [hl,hu]
#print axioms total

end
end VortexM2.Panels
