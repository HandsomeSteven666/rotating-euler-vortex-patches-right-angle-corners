import VortexM2.TraceObservationLogLipschitz
import VortexM2.ConcreteTraceRealSlope

open Set
namespace VortexM2

theorem regularLogN_lower {s : ℝ} (hs : s∈Icc (1:ℝ) 2) (g : ℝ) :
    (1/40:ℝ)≤kernelN s g := by
  have H := complex_panel_log_numerator (s:=(s:ℂ)) (u:=(g:ℂ))
    (by simpa only [Complex.ofReal_re] using hs) (by simp) (by simp)
  simpa [kernelN,←Complex.ofReal_sub] using H

theorem regularTrace_log_abs_caps {s d g t : ℝ} (hs : s∈Icc (1:ℝ) 2)
    (hd : d∈Icc (5/2:ℝ) Real.pi) (hg : |g|≤16) (ht : |t|≤16) :
    |Real.log (kernelN s g)|≤44 ∧ |Real.log (kernelDminus d t s g)|≤44 := by
  have hg' : ‖(g:ℂ)‖≤34 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have hs' : ‖(s:ℂ)‖≤34 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have htg : ‖((t-g:ℝ):ℂ)‖≤34 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub t g).trans (by linarith)
  have hsd : ‖((s-d:ℝ):ℂ)‖≤34 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    exact ⟨by linarith [hd.2,hs.1,Real.pi_lt_d2],by linarith [hs.2,hd.1]⟩
  have hN := regularLogN_lower hs g
  have hD := regularD_lower hs hd t g
  have hN' : (1/40:ℝ)≤(Complex.cosh (g:ℂ)-Complex.cos (s:ℂ)).re := by
    simpa [←Complex.ofReal_sub,kernelN] using hN
  have hD' : (1/40:ℝ)≤(Complex.cosh ((t-g:ℝ):ℂ)-Complex.cos ((s-d:ℝ):ℂ)).re := by
    simpa [←Complex.ofReal_sub,kernelDminus] using hD
  have HN := complex_log_difference_caps hg' hs' hN'
  have HD := complex_log_difference_caps htg hsd hD'
  have hN0 : 0≤kernelN s g := by linarith
  have hD0 : 0≤kernelDminus d t s g := by linarith
  rw [←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sub] at HN HD
  change ‖Complex.log ((kernelN s g:ℝ):ℂ)‖≤44 at HN
  change ‖Complex.log ((kernelDminus d t s g:ℝ):ℂ)‖≤44 at HD
  rw [←Complex.ofReal_log hN0,Complex.norm_real,Real.norm_eq_abs] at HN
  rw [←Complex.ofReal_log hD0,Complex.norm_real,Real.norm_eq_abs] at HD
  exact ⟨HN,HD⟩

theorem regularTrace_variation {s d₁ d₂ t₁ t₂ p₁ p₂ : ℝ}
    (hs : s∈Icc (1:ℝ) 2) (hd₁ : d₁∈Icc (5/2:ℝ) Real.pi) (hd₂ : d₂∈Icc (5/2:ℝ) Real.pi)
    (ht₁ : |t₁|≤16) (hp₂ : |p₂|≤22) :
    |realRegTrace d₂ t₂ p₂ s-realRegTrace d₁ t₁ p₁ s|≤
      44*(42*|t₂-t₁|+40*|d₂-d₁|)+104*|p₂-p₁| := by
  have hs' : s∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  let g := initialNewtonProfile s
  let gp := deriv initialNewtonProfile s
  let A := Real.exp (-g)
  let B₁ := t₁+(Real.log (kernelN s g)-Real.log (kernelDminus d₁ t₁ s g))
  let B₂ := t₂+(Real.log (kernelN s g)-Real.log (kernelDminus d₂ t₂ s g))
  have hG := newCenter_goodProfile 0 (by simp [radius])
  have hg0 : 0≤g := hG.nonneg s ⟨hs'.1,hs'.2.le⟩
  have hg : |g|≤16 := by
    rw [abs_of_nonneg hg0]
    have h := hG.cap s ⟨hs'.1,hs'.2.le⟩
    change g≤5*Real.pi at h
    linarith [Real.pi_lt_d2]
  have hA : |A|≤1 := by
    unfold A
    rw [abs_of_nonneg (Real.exp_nonneg _),←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hB₁ : |B₁|≤104 := by
    have h := regularTrace_log_abs_caps hs hd₁ hg ht₁
    exact (abs_add_le _ _).trans (by linarith [abs_sub (Real.log (kernelN s g)) (Real.log (kernelDminus d₁ t₁ s g)),h.1,h.2,ht₁])
  have hΔ : |B₂-B₁|≤42*|t₂-t₁|+40*|d₂-d₁| := by
    have ht := regularD_log_lipschitz_height hs hd₂ g t₁ t₂
    have hd := regularD_log_lipschitz_phase hs hd₁ hd₂ g t₁
    have he : B₂-B₁=(t₂-t₁)-
        ((Real.log (kernelDminus d₂ t₂ s g)-Real.log (kernelDminus d₂ t₁ s g))+
         (Real.log (kernelDminus d₂ t₁ s g)-Real.log (kernelDminus d₁ t₁ s g))) := by
      unfold B₁ B₂
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (Real.log (kernelDminus d₂ t₂ s g)-Real.log (kernelDminus d₂ t₁ s g))
        (Real.log (kernelDminus d₂ t₁ s g)-Real.log (kernelDminus d₁ t₁ s g))]
  have hP : |gp-p₂|≤44 := (abs_sub _ _).trans (by linarith [initial_real_slope_bound hs',hp₂])
  have hN : 0≤kernelN s g := (by norm_num : (0:ℝ)≤1/40).trans (regularLogN_lower hs g)
  have hD₁ : 0≤kernelDminus d₁ t₁ s g := (by norm_num : (0:ℝ)≤1/40).trans (regularD_lower hs hd₁ t₁ g)
  have hD₂ : 0≤kernelDminus d₂ t₂ s g := (by norm_num : (0:ℝ)≤1/40).trans (regularD_lower hs hd₂ t₂ g)
  rw [realRegTrace_eq_exp_log hs' hN hD₂,realRegTrace_eq_exp_log hs' hN hD₁]
  change |A*(gp-p₂)*B₂-A*(gp-p₁)*B₁|≤_
  rw [show A*(gp-p₂)*B₂-A*(gp-p₁)*B₁ = A*((gp-p₂)*(B₂-B₁)+(p₁-p₂)*B₁) by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_right hA (abs_nonneg _)).trans ?_
  rw [one_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm p₁ p₂]
  have h11 := mul_le_mul hP hΔ (abs_nonneg _) (by norm_num : (0:ℝ)≤44)
  have h22 := mul_le_mul_of_nonneg_left hB₁ (abs_nonneg (p₂-p₁))
  linarith

#print axioms regularTrace_variation
end VortexM2
