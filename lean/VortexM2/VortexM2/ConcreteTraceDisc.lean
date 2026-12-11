import VortexM2.ConcreteTraceLogCaps
import VortexM2.AnalyticRegularSource

open Set Metric
namespace VortexM2

theorem firstTrace_concrete_disc {z : ℂ} {d t p : ℝ}
    (hz : z∈closedBall (3/2:ℂ) (1/16384)) (hd : d∈Icc (5/2:ℝ) Real.pi)
    (ht : |t|≤16) (hp : |p|≤22) :
    AnalyticAt ℂ (complexRegTrace d t p) z ∧ ‖complexRegTrace d t p z‖≤100000 := by
  have hM : (3/2:ℝ)∈Icc (1:ℝ) 2 := by norm_num
  have hpM : (3/2:ℝ)∈Ioo (0:ℝ) Real.pi := ⟨by norm_num,by linarith [Real.pi_gt_d2]⟩
  have hdist : ‖z-(3/2:ℂ)‖≤1/16384 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have h1 : z.re∈Icc (1:ℝ) 2 := by
    have h := (Complex.abs_re_le_norm (z-(3/2:ℂ))).trans hdist
    have he := abs_le.mp h
    norm_num [Complex.sub_re,Complex.div_re] at he
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  have h2 : |z.im|≤1/64 := by
    have h := ((Complex.abs_im_le_norm (z-(3/2:ℂ))).trans hdist).trans
      (by norm_num : (1/16384:ℝ)≤1/64)
    simpa [Complex.sub_im,Complex.div_im] using h
  have hnz : ‖z‖≤2 := by
    have he : ‖(3/2:ℂ)‖=3/2 := by
      rw [show (3/2:ℂ)=((3/2:ℝ):ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have h := norm_add_le (z-(3/2:ℂ)) (3/2:ℂ)
    rw [sub_add_cancel,he] at h
    linarith
  let g := complexNewCenter z
  let g₀ := initialNewtonProfile (3/2)
  have hdG : ‖g-(g₀:ℂ)‖≤1/50 := by
    have h := complexProfile_regular_close hM (by push_cast; exact hdist.trans (by norm_num : (1/16384:ℝ)≤1/5000))
    rw [complexNewCenter_real hpM] at h
    push_cast at h
    exact h.trans (by linarith)
  have hGi : |g.im|≤1/50 := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (g-(g₀:ℂ))).trans hdG
  have hg₀ := newCenter_goodProfile 0 (by simp [radius])
  have hG₀ : 0≤g₀ ∧ g₀≤5*Real.pi :=
    ⟨hg₀.nonneg _ ⟨hpM.1,hpM.2.le⟩, hg₀.cap _ ⟨hpM.1,hpM.2.le⟩⟩
  have hGre : -(1/50:ℝ)≤g.re := by
    have h := abs_le.mp ((Complex.abs_re_le_norm (g-(g₀:ℂ))).trans hdG)
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith [h.1,hG₀.1]
  have hGn : ‖g‖≤17 := by
    have h := norm_add_le (g-(g₀:ℂ)) (g₀:ℂ)
    rw [sub_add_cancel, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hG₀.1] at h
    linarith [hG₀.2,Real.pi_lt_d2]
  have hN : (1/40:ℝ)≤(complexRegN z).re :=
    complex_panel_log_numerator h1 h2 (hGi.trans (by norm_num))
  have hD : (1/40:ℝ)≤(complexRegD d t z).re := by
    apply complex_panel_log_denominator h1 h2 hd
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using hGi.trans
      (by norm_num : (1/50:ℝ)≤1/10)
  have htn : ‖(t:ℂ)‖≤16 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hpn : ‖(p:ℂ)‖≤22 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hp
  have hds : ‖(d:ℂ)‖≤4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hd.1])]
    linarith [hd.2,Real.pi_lt_d2]
  have hNlog : ‖Complex.log (complexRegN z)‖≤44 :=
    complex_log_difference_caps (hGn.trans (by norm_num)) (hnz.trans (by norm_num)) hN
  have hDlog : ‖Complex.log (complexRegD d t z)‖≤44 :=
    complex_log_difference_caps ((norm_sub_le _ _).trans (by linarith [htn,hGn]))
      ((norm_sub_le _ _).trans (by linarith [hnz,hds])) hD
  have hexp : ‖Complex.exp (-g)‖≤2 := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact (Real.exp_le_exp.mpr (by linarith [hGre] : -g.re≤1/50)).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num : (1:ℝ)/(1-1/50)≤2))
  have hder : ‖deriv complexNewCenter z-(p:ℂ)‖≤422 :=
    (norm_sub_le _ _).trans (by linarith [concretePanel_profile_deriv hz,hpn])
  have hfac : ‖(t:ℂ)+Complex.log (complexRegN z)-Complex.log (complexRegD d t z)‖≤104 :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le (t:ℂ) (Complex.log (complexRegN z)),htn,hNlog,hDlog])
  constructor
  · apply complexRegTrace_analyticAt
    · exact complexProfile_analytic_near_regular hM (by push_cast; exact hdist.trans (by norm_num : (1/16384:ℝ)≤1/16))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  · unfold complexRegTrace
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hexp hder (norm_nonneg _) (by norm_num)) hfac
      (norm_nonneg _) (by norm_num)).trans (by norm_num)

#print axioms firstTrace_concrete_disc
end VortexM2
