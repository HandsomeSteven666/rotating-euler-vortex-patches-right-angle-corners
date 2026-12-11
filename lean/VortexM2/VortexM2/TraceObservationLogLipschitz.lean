import VortexM2.RatSampleIntegrated
import VortexM2.ConcreteTraceLogCaps

open Set
namespace VortexM2

theorem regularD_lower {s d : ℝ} (hs : s∈Icc (1:ℝ) 2) (hd : d∈Icc (5/2:ℝ) Real.pi)
    (t g : ℝ) : (1/40:ℝ) ≤ kernelDminus d t s g := by
  have H := complex_panel_log_denominator (s:=(s:ℂ)) (u:=((t-g:ℝ):ℂ))
    (by simpa only [Complex.ofReal_re] using hs)
    (by simp) hd (by simp)
  simpa [kernelDminus,←Complex.ofReal_sub] using H

theorem abs_sinh_le_cosh_observation (u : ℝ) : |Real.sinh u|≤Real.cosh u := by
  rw [Real.sinh_eq,Real.cosh_eq]
  exact abs_le.mpr ⟨by linarith [Real.exp_nonneg u],by linarith [Real.exp_nonneg (-u)]⟩

theorem regularD_log_lipschitz_height {s d : ℝ} (hs : s∈Icc (1:ℝ) 2)
    (hd : d∈Icc (5/2:ℝ) Real.pi) (g t₁ t₂ : ℝ) :
    |Real.log (kernelDminus d t₂ s g)-Real.log (kernelDminus d t₁ s g)|≤41*|t₂-t₁| := by
  let F := fun t : ℝ => Real.log (kernelDminus d t s g)
  have hd' (t : ℝ) : HasDerivAt F (Real.sinh (t-g)/kernelDminus d t s g) t := by
    have h1 := (Real.hasDerivAt_cosh (t-g)).comp t ((hasDerivAt_id t).sub_const g)
    have h2 := h1.sub_const (Real.cos (s-d))
    have hp : 0<kernelDminus d t s g := (by norm_num : (0:ℝ)<1/40).trans_le (regularD_lower hs hd t g)
    simpa [F,kernelDminus,id] using h2.log (show Real.cosh (t-g)-Real.cos (s-d)≠0 from hp.ne')
  have hbound (t : ℝ) : ‖deriv F t‖≤41 := by
    rw [(hd' t).deriv,Real.norm_eq_abs,abs_div,abs_of_nonneg ((regularD_lower hs hd t g).trans' (by norm_num))]
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/40).trans_le (regularD_lower hs hd t g))).2
    have H := abs_sinh_le_cosh_observation (t-g)
    change |Real.sinh (t-g)|≤41*(Real.cosh (t-g)-Real.cos (s-d))
    have hD := regularD_lower hs hd t g
    change (1/40:ℝ)≤Real.cosh (t-g)-Real.cos (s-d) at hD
    linarith [Real.cos_le_one (s-d)]
  simpa only [F,Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd' t).differentiableAt) (fun t _ => hbound t) (mem_univ t₁) (mem_univ t₂)

theorem regularD_log_lipschitz_phase {s : ℝ} (hs : s∈Icc (1:ℝ) 2)
    {d₁ d₂ : ℝ} (h₁ : d₁∈Icc (5/2:ℝ) Real.pi) (h₂ : d₂∈Icc (5/2:ℝ) Real.pi) (g t : ℝ) :
    |Real.log (kernelDminus d₂ t s g)-Real.log (kernelDminus d₁ t s g)|≤40*|d₂-d₁| := by
  let F := fun d : ℝ => Real.log (kernelDminus d t s g)
  have hd' (d : ℝ) (hd : d∈Icc (5/2:ℝ) Real.pi) :
      HasDerivAt F (-Real.sin (s-d)/kernelDminus d t s g) d := by
    have h1 := (Real.hasDerivAt_cos (s-d)).comp d ((hasDerivAt_id d).const_sub s)
    have h2 := h1.const_sub (Real.cosh (t-g))
    have hp : 0<kernelDminus d t s g := (by norm_num : (0:ℝ)<1/40).trans_le (regularD_lower hs hd t g)
    simpa [F,kernelDminus,id] using h2.log (show Real.cosh (t-g)-Real.cos (s-d)≠0 from hp.ne')
  have hbound (d : ℝ) (hd : d∈Icc (5/2:ℝ) Real.pi) : ‖deriv F d‖≤40 := by
    have hD := regularD_lower hs hd t g
    have hp : 0<kernelDminus d t s g := (by norm_num : (0:ℝ)<1/40).trans_le hD
    rw [(hd' d hd).deriv,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hp.le]
    apply (div_le_iff₀ hp).2
    linarith [Real.abs_sin_le_one (s-d)]
  simpa only [F,Real.norm_eq_abs] using (convex_Icc (5/2:ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
    (fun d hd => (hd' d hd).differentiableAt) hbound h₁ h₂

#print axioms regularD_log_lipschitz_height
#print axioms regularD_log_lipschitz_phase
end VortexM2
