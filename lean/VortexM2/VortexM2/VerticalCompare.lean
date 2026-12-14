import VortexM2.VerticalDerivative

open Set MeasureTheory
namespace VortexM2.Vertical
open Reflected
noncomputable section

variable {r d x y v : ℝ}

theorem mass_anti (hv : 0 < v) : AntitoneOn (mass v) (Icc 0 Real.pi) := by
  intro x hx y hy h
  exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr hv.le)
    (kernelN_angle_pos hv.ne' x) (sub_le_sub le_rfl
      (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 h))

theorem zeroJ (r : ℝ) (hv : 0 < v) :
    J r 0 v = 2*(∫ s in r..Real.pi, mass v s) := by
  unfold J pair
  simp only [add_zero,sub_zero]
  rw [intervalIntegral.integral_add ((mass_cont hv).intervalIntegrable _ _)
    ((mass_cont hv).intervalIntegrable _ _)]
  ring

theorem zero_le (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) : J r 0 v ≤ width r := by
  rw [zeroJ r hv,width]
  rcases le_total (mass v r) 1 with h|h
  · have hh := intervalIntegral.integral_mono_on hr.2
      ((mass_cont hv).intervalIntegrable (μ := volume) r Real.pi)
      ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable _ _)
      (fun s hs => (mass_anti hv hr ⟨hr.1.trans hs.1,hs.2⟩ hs.1).trans h)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith
  have hh := intervalIntegral.integral_mono_on hr.1
    ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable (μ := volume) 0 r)
    ((mass_cont hv).intervalIntegrable _ _)
    (fun s hs => h.trans (mass_anti hv ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((mass_cont hv).intervalIntegrable (μ := volume) 0 r)
    ((mass_cont hv).intervalIntegrable r Real.pi)
  have hp : (∫ s in (0:ℝ)..Real.pi, mass v s) = Real.pi := poisson_half_mean hv
  linarith

theorem angleJ (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi) (hv : 0 < v) :
    J r 0 v ≤ J r d v := by
  let A (t : ℝ) := ∫ s in (0:ℝ)..t, mass v s
  have hc := mass_cont hv
  have ha (t : ℝ) : HasDerivAt A (mass v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp (u w : ℝ) : (∫ s in u..w, mass v s) = A w - A u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable u w)
    unfold A
    linarith
  let g (t : ℝ) := J r t v
  have he : g = fun t => (A (Real.pi-t)-A (r-t))+(A (Real.pi+t)-A (r+t)) := by
    funext t
    have hm : Continuous (fun s => mass v (s-t)) := hc.comp (continuous_id.sub continuous_const)
    have hq : Continuous (fun s => mass v (s+t)) := hc.comp (continuous_id.add continuous_const)
    unfold g J pair
    rw [intervalIntegral.integral_add (hm.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,hp,hp]
  have hg (t : ℝ) : HasDerivAt g (mass v (r-t)-mass v (r+t)) t := by
    have sub (u : ℝ) := (ha (u-t)).comp t ((hasDerivAt_id' t).const_sub u)
    have add (u : ℝ) := (ha (u+t)).comp t ((hasDerivAt_id' t).const_add u)
    have hh : mass v (Real.pi+t) = mass v (Real.pi-t) := by
      simp only [mass,kernelN,add_comm Real.pi t,Real.cos_add_pi,Real.cos_pi_sub]
    rw [he]
    convert ((sub Real.pi).sub (sub r)).add ((add Real.pi).sub (add r)) using 1
    rw [hh]
    ring
  have hx : MonotoneOn g (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Icc 0 Real.pi := interior_subset ht
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr hv.le) (kernelN_angle_pos hv.ne' _)
    rw [kernelN,kernelN,Real.cos_sub,Real.cos_add]
    linarith [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)]
  exact hx (left_mem_Icc.mpr Real.pi_pos.le) hd hd.1

theorem increasing (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 (Real.pi/2)) (hdr : d ≤ r) :
    MonotoneOn (J r d) (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hx => (dJ d hr hx).continuousAt.continuousWithinAt)
    (fun _ hx => (dJ d hr (interior_subset hx)).hasDerivWithinAt)
  intro v hv
  have hp : 0 < v := interior_subset hv
  rw [tilt_id d r hp]
  have hc : 0 ≤ Real.cos d := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hd.1,Real.pi_pos]) hd.2
  have hu := (Real.cos_le_cos_of_nonneg_of_le_pi hd.1 hr.2 hdr).trans
    (le_mul_of_one_le_right hc (Real.one_le_cosh v))
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)) (sub_nonneg.mpr hu))
    (mul_pos (kernelN_angle_pos hp.ne' _) (kernelN_angle_pos hp.ne' _)).le

theorem lower_change (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) (hxy : x ≤ y) {D : ℝ}
    (h : ∀ v ∈ Icc x y, D ≤ J r d v) : D*(y-x) ≤ F r d y - F r d x := by
  have hh (v : ℝ) (hv : v ∈ Icc x y) := dF d hr (hx.trans_le hv.1)
  apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
    (fun v hv => (hh v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hh v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    _ x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  intro v hv
  rw [(hh v (interior_subset hv)).deriv]
  exact h v (interior_subset hv)

theorem upper_change (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) (hxy : x ≤ y) {D : ℝ}
    (h : ∀ v ∈ Icc x y, J r 0 v ≤ D) : F r 0 y - F r 0 x ≤ D*(y-x) := by
  have hh (v : ℝ) (hv : v ∈ Icc x y) := dF 0 hr (hx.trans_le hv.1)
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    (fun v hv => (hh v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hh v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    _ x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  intro v hv
  rw [(hh v (interior_subset hv)).deriv]
  exact h v (interior_subset hv)

#print axioms increasing
end
end VortexM2.Vertical
