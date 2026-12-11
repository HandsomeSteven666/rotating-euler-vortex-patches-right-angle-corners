import VortexM2.Gauss32AnalyticError
import VortexM2.RegularPanelJoukowski

open Set Finset MeasureTheory
namespace VortexM2

theorem gauss32_analytic_centered_error {F : ℂ→ℂ} {M : ℝ} (c : ℂ)
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z-c‖≤M)
    (hf : IntervalIntegrable (fun s : ℝ => (F ((2*s-1:ℝ):ℂ)).re) volume 0 1) :
    |(∫ s in (0:ℝ)..1, (F ((2*s-1:ℝ):ℂ)).re)-
      (∑ i : Fin 32, gauss32Weight i*(F ((2*gauss32Node i-1:ℝ):ℂ)).re)| ≤ (8/2^64)*M := by
  let G := fun z : ℂ => F z-c
  have hJ : (joukowskiPull G) = fun z=>joukowskiPull F z-c := rfl
  have haG : AnalyticOnNhd ℂ (joukowskiPull G) unitAnnulus := by
    rw [hJ]
    exact ha.sub analyticOnNhd_const
  have hMG : ∀ z∈unitAnnulus, ‖joukowskiPull G z‖≤M := by rw [hJ]; exact hM
  have hfG : IntervalIntegrable (fun s : ℝ => (G ((2*s-1:ℝ):ℂ)).re) volume 0 1 := by
    simp only [G,Complex.sub_re]
    exact hf.sub (intervalIntegrable_const)
  have h := gauss32_analytic_error haG hMG hfG
  simp only [G,Complex.sub_re] at h
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,one_smul] at h
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,gauss32Weight_mass,one_mul] at h
  have he (a b C : ℝ) : a-C-(b-C)=a-b := by ring
  rwa [he] at h

theorem gauss32_analytic_min_error {F : ℂ→ℂ} {M M' : ℝ} (c : ℂ)
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M)
    (hM' : ∀ z∈unitAnnulus, ‖joukowskiPull F z-c‖≤M')
    (hf : IntervalIntegrable (fun s : ℝ => (F ((2*s-1:ℝ):ℂ)).re) volume 0 1) :
    |(∫ s in (0:ℝ)..1, (F ((2*s-1:ℝ):ℂ)).re)-
      (∑ i : Fin 32, gauss32Weight i*(F ((2*gauss32Node i-1:ℝ):ℂ)).re)| ≤ (8/2^64)*min M M' := by
  rcases le_total M M' with h|h
  · rw [min_eq_left h]
    exact gauss32_analytic_error ha hM hf
  · rw [min_eq_right h]
    exact gauss32_analytic_centered_error c ha hM' hf

#print axioms gauss32_analytic_min_error

theorem panelJoukowski_distance_exact_scale {m h : ℝ} (hh : 0≤h) {w : ℂ}
    (hw1 : (1/2:ℝ)≤‖w‖) (hw2 : ‖w‖≤2) :
    dist (panelJoukowski m h w) (m:ℂ)≤(5/4)*h := by
  have hr : 0<‖w‖ := by linarith
  have hn : ‖w‖+‖w‖⁻¹≤5/2 := by
    apply le_of_mul_le_mul_right _ hr
    · have hcross := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hw2)
      have he : (‖w‖+‖w‖⁻¹)*‖w‖=‖w‖^2+1 := by field_simp; ring
      rw [he]
      nlinarith only [hcross]
  have hsum : ‖w+w⁻¹‖≤5/2 := (norm_add_le _ _).trans (by simpa only [norm_inv] using hn)
  unfold panelJoukowski
  rw [dist_eq_norm,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hh,Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hsum hh]

#print axioms panelJoukowski_distance_exact_scale
end VortexM2
