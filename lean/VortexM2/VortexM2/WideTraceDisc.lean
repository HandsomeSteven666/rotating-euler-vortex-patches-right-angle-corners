import VortexM2.WidePanelGeometry
import VortexM2.WideComplexLog

open Set Metric
namespace VortexM2

theorem firstTrace_wide_disc {z : ℂ} {d t p m : ℝ}
    (hm : m∈Icc (1:ℝ) 2)
    (hz : z∈closedBall (m:ℂ) (1/1536)) (hd : d∈Icc (5/2:ℝ) Real.pi)
    (ht : |t|≤16) (hp : |p|≤22) :
    AnalyticAt ℂ (complexRegTrace d t p) z ∧ ‖complexRegTrace d t p z‖≤150000 := by
  have hM := hm
  have hpM : m∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hM.1],by linarith [hM.2,Real.pi_gt_d2]⟩
  have hdist : ‖z-(m:ℂ)‖≤1/1536 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have h1 : z.re∈Icc (99/100:ℝ) (201/100) := by
    have h := (Complex.abs_re_le_norm (z-(m:ℂ))).trans hdist
    have he := abs_le.mp h
    simp only [Complex.sub_re,Complex.ofReal_re] at he
    exact ⟨by linarith [he.1,hm.1],by linarith [he.2,hm.2]⟩
  have h2 : |z.im|≤1/64 := by
    have h := ((Complex.abs_im_le_norm (z-(m:ℂ))).trans hdist).trans
      (by norm_num : (1/1536:ℝ)≤1/64)
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using h
  have hnz : ‖z‖≤3 := by
    have he : ‖(m:ℂ)‖=m := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hm.1])]
    have h := norm_add_le (z-(m:ℂ)) (m:ℂ)
    rw [sub_add_cancel,he] at h
    linarith [hm.2]
  let g := complexNewCenter z
  let g₀ := initialNewtonProfile m
  have hdG : ‖g-(g₀:ℂ)‖≤1/5 := by
    have h := complexProfile_wide_close hM (by exact hdist.trans (by norm_num : (1/1536:ℝ)≤1/512))
    rw [complexNewCenter_real hpM] at h
    exact h.trans (by linarith)
  have hGi : |g.im|≤1/5 := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (g-(g₀:ℂ))).trans hdG
  have hg₀ := newCenter_goodProfile 0 (by simp [radius])
  have hG₀ : 0≤g₀ ∧ g₀≤5*Real.pi :=
    ⟨hg₀.nonneg _ ⟨hpM.1,hpM.2.le⟩, hg₀.cap _ ⟨hpM.1,hpM.2.le⟩⟩
  have hGre : -(1/5:ℝ)≤g.re := by
    have h := abs_le.mp ((Complex.abs_re_le_norm (g-(g₀:ℂ))).trans hdG)
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith [h.1,hG₀.1]
  have hGn : ‖g‖≤17 := by
    have h := norm_add_le (g-(g₀:ℂ)) (g₀:ℂ)
    rw [sub_add_cancel, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hG₀.1] at h
    linarith [hG₀.2,Real.pi_lt_d2]
  have hN : (1/80:ℝ)≤(complexRegN z).re := by
    apply complex_wide_log_gap _ _ h2 hGi
    · rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.2,Real.pi_gt_d2]
    · rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.1]
  have hD : (1/80:ℝ)≤(complexRegD d t z).re := by
    apply complex_wide_log_gap
    · simp only [Complex.sub_re,Complex.ofReal_re]
      exact abs_le.mpr ⟨by linarith [h1.1,hd.2],by linarith [h1.2,hd.1,Real.pi_pos]⟩
    · simp only [Complex.sub_re,Complex.ofReal_re]
      rw [abs_of_neg (by linarith [h1.2,hd.1])]
      linarith [h1.2,hd.1]
    · simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using h2
    · simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hGi
  have htn : ‖(t:ℂ)‖≤16 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hpn : ‖(p:ℂ)‖≤22 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hp
  have hds : ‖(d:ℂ)‖≤4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hd.1])]
    linarith [hd.2,Real.pi_lt_d2]
  have hNlog : ‖Complex.log (complexRegN z)‖≤44 :=
    complex_log_wide_caps (hGn.trans (by norm_num)) (hnz.trans (by norm_num)) hN
  have hDlog : ‖Complex.log (complexRegD d t z)‖≤44 :=
    complex_log_wide_caps ((norm_sub_le _ _).trans (by linarith [htn,hGn]))
      ((norm_sub_le _ _).trans (by linarith [hnz,hds])) hD
  have hexp : ‖Complex.exp (-g)‖≤2 := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact (Real.exp_le_exp.mpr (by linarith [hGre] : -g.re≤1/5)).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num : (1:ℝ)/(1-1/5)≤2))
  have hder : ‖deriv complexNewCenter z-(p:ℂ)‖≤542 :=
    (norm_sub_le _ _).trans (by linarith [widePanel_profile_deriv hM hz,hpn])
  have hfac : ‖(t:ℂ)+Complex.log (complexRegN z)-Complex.log (complexRegD d t z)‖≤104 :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le (t:ℂ) (Complex.log (complexRegN z)),htn,hNlog,hDlog])
  constructor
  · apply complexRegTrace_analyticAt
    · exact complexProfile_analytic_near_regular hM (by exact hdist.trans (by norm_num : (1/1536:ℝ)≤1/16))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  · unfold complexRegTrace
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hexp hder (norm_nonneg _) (by norm_num)) hfac
      (norm_nonneg _) (by norm_num)).trans (by norm_num)


#print axioms firstTrace_wide_disc
end VortexM2
