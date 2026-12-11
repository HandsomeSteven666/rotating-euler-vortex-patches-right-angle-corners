import VortexM2.MultiplierRemainder
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem log_one_add_shift_formula {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    (∫ x in (0:ℝ)..l, Real.log (1+a/x)) =
     l*Real.log (1+a/l)+a*Real.log (1+l/a) := by
  have hc : IntervalIntegrable (fun x : ℝ => Real.log (x+a)) volume 0 l := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    apply (continuous_id.add continuous_const).continuousOn.log
    intro x hx
    exact ne_of_gt (by simpa using add_pos_of_nonneg_of_pos hx.1 ha)
  have hh : (∫ x in (0:ℝ)..l, Real.log (1+a/x)) =
      ∫ x in (0:ℝ)..l, Real.log (x+a)-Real.log x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hl.le]
    apply Eventually.of_forall
    intro x hx
    have hp : 0 < x+a := add_pos hx.1 ha
    rw [show 1+a/x=(x+a)/x by field_simp [hx.1.ne'], Real.log_div hp.ne' hx.1.ne']
  rw [hh,intervalIntegral.integral_sub hc intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_comp_add_right, zero_add, integral_log,integral_log]
  have hs : 0<l+a := add_pos hl ha
  rw [show 1+a/l=(l+a)/l by field_simp [hl.ne'],
    show 1+l/a=(l+a)/a by field_simp [ha.ne']; ring,
    Real.log_div hs.ne' hl.ne',Real.log_div hs.ne' ha.ne']
  simp only [zero_mul,add_zero,sub_zero]
  ring

theorem log_one_add_shift_bound {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    (∫ x in (0:ℝ)..l, Real.log (1+a/x)) ≤ a*(1+Real.log (1+l/a)) := by
  rw [log_one_add_shift_formula ha hl]
  have h := Real.log_le_sub_one_of_pos (show 0<1+a/l by positivity)
  have hm := mul_le_mul_of_nonneg_left h hl.le
  rw [show l*((1+a/l)-1)=a by field_simp [hl.ne']] at hm
  linarith

theorem log_one_add_ratio_intervalIntegrable {a l : ℝ} (ha : 0<a) (hl : 0≤l) :
    IntervalIntegrable (fun x : ℝ => Real.log (1+a/x)) volume 0 l := by
  have hc : IntervalIntegrable (fun x : ℝ => Real.log (x+a)) volume 0 l := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl]
    apply (continuous_id.add continuous_const).continuousOn.log
    intro x hx
    exact ne_of_gt (by simpa using add_pos_of_nonneg_of_pos hx.1 ha)
  apply (hc.sub intervalIntegral.intervalIntegrable_log').congr
  have hm := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=uIoc (0:ℝ) l) measurableSet_uIoc
  filter_upwards [hm] with x hx
  rw [uIoc_of_le hl] at hx
  have hp : 0 < x+a := add_pos hx.1 ha
  rw [show 1+a/x=(x+a)/x by field_simp [hx.1.ne'], Real.log_div hp.ne' hx.1.ne']

theorem log_shift_integral_tendsto_zero {l : ℝ} (hl : 0<l) :
    Tendsto (fun a => ∫ x in (0:ℝ)..l, Real.log (1+a/x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto (fun a : ℝ => l*Real.log (1+a/l)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).add (h0.div_const l))
    simp only [zero_div,add_zero] at h
    simpa only [Real.log_one,mul_zero] using (h.log one_ne_zero).const_mul l
  have hB : Tendsto (fun a : ℝ => a*Real.log (a+l)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := h0.add_const l
    simp only [zero_add] at h
    simpa only [zero_mul] using h0.mul (h.log hl.ne')
  have hC : Tendsto (fun a : ℝ => a*Real.log a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
  have hh := hA.add (hB.sub hC)
  simp only [sub_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0<a := ha
  rw [log_one_add_shift_formula hap hl,show 1+l/a=(a+l)/a by field_simp [hap.ne'],
    Real.log_div (add_pos hap hl).ne' hap.ne']
  ring

theorem log_abs_shift_symmetric_core {a l c : ℝ} (ha : 0<a) (hl : 0<l) :
    IntervalIntegrable (fun x => Real.log (1+a/|x-c|)) volume (c-l) (c+l) ∧
    (∫ x in (c-l)..(c+l), Real.log (1+a/|x-c|)) =
      2*(∫ x in (0:ℝ)..l, Real.log (1+a/x)) := by
  let f := fun x : ℝ => Real.log (1+a/x)
  have hi : IntervalIntegrable f volume 0 l := log_one_add_ratio_intervalIntegrable ha hl.le
  have h1 : IntervalIntegrable (fun x => f (c-x)) volume (c-l) c := by
    simpa only [sub_zero] using (hi.comp_sub_left c).symm
  have h2 : IntervalIntegrable (fun x => f (x-c)) volume c (c+l) := by
    simpa only [zero_add,add_zero,add_comm] using hi.comp_sub_right c
  have h1e : EqOn (fun x => f (c-x)) (fun x => f |x-c|) (uIcc (c-l) c) := by
    intro x hx
    rw [uIcc_of_le (by linarith : c-l≤c)] at hx
    change f (c-x)=f |x-c|
    rw [abs_of_nonpos (by linarith [hx.2] : x-c≤0), neg_sub]
  have h2e : EqOn (fun x => f (x-c)) (fun x => f |x-c|) (uIcc c (c+l)) := by
    intro x hx
    rw [uIcc_of_le (by linarith : c≤c+l)] at hx
    change f (x-c)=f |x-c|
    rw [abs_of_nonneg (by linarith [hx.1] : 0≤x-c)]
  have h1i := h1.congr ((ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_uIoc).mono
    (fun _ hx => h1e (uIoc_subset_uIcc hx)))
  have h2i := h2.congr ((ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_uIoc).mono
    (fun _ hx => h2e (uIoc_subset_uIcc hx)))
  refine ⟨h1i.trans h2i,?_⟩
  change (∫ x in (c-l)..(c+l), f |x-c|)=2*(∫ x in (0:ℝ)..l,f x)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i,
    ← intervalIntegral.integral_congr h1e,← intervalIntegral.integral_congr h2e,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_right]
  simp only [sub_self,add_sub_cancel_left,sub_sub_cancel, two_mul]

theorem log_abs_shift_symmetric {a l c : ℝ} (ha : 0<a) (hl : 0<l) :
    (∫ x in (c-l)..(c+l), Real.log (1+a/|x-c|)) =
      2*(∫ x in (0:ℝ)..l, Real.log (1+a/x)) :=
  (log_abs_shift_symmetric_core ha hl).2

theorem log_abs_shift_phase_bound {a c : ℝ} (ha : 0<a) (hc : |c|≤3*Real.pi) :
    IntervalIntegrable (fun x => Real.log (1+a/|x-c|)) volume 0 Real.pi ∧
    (∫ x in (0:ℝ)..Real.pi, Real.log (1+a/|x-c|)) ≤
      2*(∫ x in (0:ℝ)..(4*Real.pi), Real.log (1+a/x)) := by
  have hPL : 0<4*Real.pi := by positivity
  obtain ⟨hi,he⟩ := log_abs_shift_symmetric_core (c:=c) ha hPL
  have hc' := abs_le.mp hc
  have hleft : c-4*Real.pi≤0 := by linarith [Real.pi_pos]
  have hright : Real.pi≤c+4*Real.pi := by linarith
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact hi.1.mono_set (Ioc_subset_Ioc hleft hright)
  · rw [← he]
    exact intervalIntegral.integral_mono_interval hleft Real.pi_pos.le hright
      (Eventually.of_forall fun x => Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hi

#print axioms log_one_add_shift_formula
#print axioms log_one_add_shift_bound
#print axioms log_shift_integral_tendsto_zero
#print axioms log_abs_shift_symmetric
#print axioms log_abs_shift_phase_bound
end VortexM2
