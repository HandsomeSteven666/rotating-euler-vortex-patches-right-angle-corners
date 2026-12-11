import VortexM2.WideRegularPanel

open Set Finset MeasureTheory Metric
namespace VortexM2

theorem widenedTrace_wide_disc {z : ℂ} {d t p m : ℝ}
    (hm : m∈Icc (1:ℝ) 2)
    (hz : z∈closedBall (m:ℂ) (1/1536)) (hd : d∈Icc (5/2:ℝ) 4)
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
      exact abs_le.mpr ⟨by linarith [h1.1,hd.2,Real.pi_gt_d2],by linarith [h1.2,hd.1,Real.pi_pos]⟩
    · simp only [Complex.sub_re,Complex.ofReal_re]
      rw [abs_of_neg (by linarith [h1.2,hd.1])]
      linarith [h1.2,hd.1]
    · simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using h2
    · simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hGi
  have htn : ‖(t:ℂ)‖≤16 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hpn : ‖(p:ℂ)‖≤22 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hp
  have hds : ‖(d:ℂ)‖≤4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hd.1])]
    exact hd.2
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


theorem widenedRealRegTrace_gauss_of_annulus {d t Gpd m h M : ℝ}
    (hh : h>0) (hcont : ContinuousOn (realRegTrace d t Gpd) (Icc (1:ℝ) 2))
    (hcell : Icc (m-h) (m+h)⊆Icc (1:ℝ) 2)
    (hA : AnalyticOnNhd ℂ (complexRegTrace d t Gpd ∘ panelJoukowski m h) unitAnnulus)
    (hM : ∀ w∈unitAnnulus, ‖complexRegTrace d t Gpd (panelJoukowski m h w)‖≤M) :
    |(∫ s in m-h..m+h, realRegTrace d t Gpd s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace d t Gpd (m+h*(2*gauss32Node i-1)))| ≤ (2*h)*((8/2^64)*M) := by
  let F := fun z : ℂ => complexRegTrace d t Gpd ((m:ℂ)+(h:ℂ)*z)
  have he : joukowskiPull F = complexRegTrace d t Gpd ∘ panelJoukowski m h := by
    funext w
    unfold joukowskiPull F panelJoukowski
    simp only [Function.comp_apply]
    congr 1
    ring
  have ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus := he.symm ▸ hA
  have hMb : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M := by
    intro z hz
    rw [he]
    exact hM z hz
  let f := realRegTrace d t Gpd
  have hc : ContinuousOn f (Icc (1:ℝ) 2) := hcont
  have hi : IntervalIntegrable (fun s : ℝ => (F ((2*s-1:ℝ):ℂ)).re) volume 0 1 := by
    have heq (s : ℝ) : (F ((2*s-1:ℝ):ℂ)).re=f (m+h*(2*s-1)) := by
      unfold F f realRegTrace
      push_cast
      rfl
    simp_rw [heq]
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply hc.comp (Continuous.continuousOn (by fun_prop))
    intro s hs
    apply hcell
    change m+h*(2*s-1)∈Icc (m-h) (m+h)
    exact ⟨by nlinarith [mul_nonneg hh.le hs.1],by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hs.2)]⟩
  have hE := gauss32_analytic_error ha hMb hi
  have heq (s : ℝ) : (F ((2*s-1:ℝ):ℂ)).re=f (m+h*(2*s-1)) := by
    unfold F f realRegTrace
    push_cast
    rfl
  simp_rw [heq] at hE
  have hScale : (∫ s in m-h..m+h, f s) = (2*h)*(∫ u in (0:ℝ)..1, f (m+h*(2*u-1))) := by
    have hjac := intervalIntegral.smul_integral_comp_mul_add f (a:=(0:ℝ)) (b:=1) (2*h) (m-h)
    have h₁ : (fun u : ℝ => f ((2*h)*u+(m-h))) = fun u => f (m+h*(2*u-1)) := by
      funext u
      congr 1
      ring
    rw [h₁] at hjac
    simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,show 2*h+(m-h)=m+h by ring] using hjac.symm
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : 0≤2*h)
  rw [hScale,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*h)]
  exact hE'


theorem reflectedRegularTrace_gauss_wide {L m : ℝ} (hL : L∈Ioc (1:ℝ) (6/5))
    (hm : m∈Icc (1+1/2048:ℝ) (2-1/2048)) :
    let d := Real.pi*Real.exp (1-L)
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let h : ℝ := 1/2048
    |(∫ s in m-h..m+h, realRegTrace (2*Real.pi-d) t (-p) s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace (2*Real.pi-d) t (-p) (m+h*(2*gauss32Node i-1)))| ≤ (2*h)*((8/2^64)*150000) := by
  intro d t p h
  have hLc : L∈Icc (1:ℝ) (6/5) := ⟨hL.1.le,hL.2⟩
  have hd := firstObservation_d_range hLc
  change d∈Icc (5/2:ℝ) Real.pi at hd
  have hdi : d∈Ioo (0:ℝ) Real.pi := by
    refine ⟨by linarith [hd.1],?_⟩
    have hLt : Real.exp (1-L)<1 := by calc
      Real.exp (1-L) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [hL.1])
      _ = 1 := Real.exp_zero
    simpa [d] using mul_lt_mul_of_pos_left hLt Real.pi_pos
  have hp : |p|≤22 := initial_real_slope_bound hdi
  have hg := newCenter_goodProfile 0 (by simp [radius])
  have hw : d∈Ioc (0:ℝ) Real.pi := ⟨hdi.1,hdi.2.le⟩
  have ht₀ : 0≤t := hg.nonneg _ hw
  have ht₁ : t≤5*Real.pi := hg.cap _ hw
  have ht : |t|≤16 := by rw [abs_of_nonneg ht₀]; linarith [Real.pi_lt_d2]
  have hshift : 2*Real.pi-d∈Icc (5/2:ℝ) 4 :=
    ⟨by linarith [hd.2,Real.pi_gt_d2],by linarith [hd.1,Real.pi_lt_d2]⟩
  have hp' : |-p|≤22 := by simpa only [abs_neg] using hp
  have hcont : ContinuousOn (realRegTrace (2*Real.pi-d) t (-p)) (Icc (1:ℝ) 2) := by
    intro s hs
    have ha := (widenedTrace_wide_disc hs (z:=(s:ℂ))
      (mem_closedBall_self (by norm_num)) hshift ht hp').1
    exact (Complex.continuous_re.continuousAt.comp
      (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hh : 0<h := by norm_num [h]
  have hcell : Icc (m-h) (m+h)⊆Icc (1:ℝ) 2 := by
    intro x hx
    rcases hx with ⟨hx₁,hx₂⟩
    norm_num [h] at hx₁ hx₂
    exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hget (w : ℂ) (hw : w∈unitAnnulus) :
      AnalyticAt ℂ (complexRegTrace (2*Real.pi-d) t (-p)) (panelJoukowski m h w) ∧
      ‖complexRegTrace (2*Real.pi-d) t (-p) (panelJoukowski m h w)‖≤150000 := by
    have hw1 : (1/2:ℝ)≤‖w‖ := by
      simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw.2
    have hw2 : ‖w‖≤2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1
    apply widenedTrace_wide_disc (show m∈Icc (1:ℝ) 2 from ⟨by linarith [hm.1],by linarith [hm.2]⟩) _ hshift ht hp'
    have hx := panelJoukowski_distance_exact_scale (m:=m) hh.le hw1 hw2
    exact (show dist (panelJoukowski m h w) (m:ℂ)≤1/1536 by
      norm_num [h] at hx ⊢
      exact hx.trans (by norm_num))
  have hA : AnalyticOnNhd ℂ (complexRegTrace (2*Real.pi-d) t (-p) ∘ panelJoukowski m h) unitAnnulus := by
    intro w hw
    have hw₀ : w≠0 := by intro he; exact hw.2 (he.symm ▸ mem_ball_self (by norm_num))
    exact (hget w hw).1.comp (panelJoukowski_analyticAt hw₀)
  have H := widenedRealRegTrace_gauss_of_annulus hh hcont hcell hA (fun w hw => (hget w hw).2)
  exact H



#print axioms reflectedRegularTrace_gauss_wide
end VortexM2

