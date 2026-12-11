import VortexM2.LaurentAnnulusBound

open Set Filter
open scoped Topology
namespace VortexM2

theorem complexNewCenter_deriv_real {s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    deriv complexNewCenter (s:ℂ) = ((deriv initialNewtonProfile s:ℝ):ℂ) := by
  have hc := (complexNewCenter_real_analyticAt hs).differentiableAt.hasDerivAt
  have hline : HasFDerivAt ((↑) : ℝ→ℂ) Complex.ofRealCLM s :=
    Complex.ofRealCLM.hasFDerivAt
  have h₁ : HasDerivAt (fun x : ℝ => complexNewCenter (x:ℂ))
      (deriv complexNewCenter (s:ℂ)) s := by
    simpa using ((hc.hasFDerivAt.restrictScalars ℝ).comp s hline).hasDerivAt
  have h₂ : HasDerivAt (fun x : ℝ => (initialNewtonProfile x:ℂ))
      ((deriv initialNewtonProfile s:ℝ):ℂ) s := by
    simpa using HasFDerivAt.comp_hasDerivAt s
      (Complex.ofRealCLM.hasFDerivAt (x:=initialNewtonProfile s))
      (initial_profile_hasDeriv hs.1 hs.2)
  have hEq : (fun x : ℝ => (initialNewtonProfile x:ℂ)) =ᶠ[𝓝 s]
      (fun x : ℝ => complexNewCenter (x:ℂ)) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hs] with x hx
    exact (complexNewCenter_real hx).symm
  exact (h₁.congr_of_eventuallyEq hEq).unique h₂

noncomputable def complexRegN (z : ℂ) : ℂ := Complex.cosh (complexNewCenter z)-Complex.cos z
noncomputable def complexRegD (d t : ℝ) (z : ℂ) : ℂ :=
  Complex.cosh ((t:ℂ)-complexNewCenter z)-Complex.cos (z-(d:ℂ))

noncomputable def complexRegTrace (d t Gpd : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-complexNewCenter z)*(deriv complexNewCenter z-(Gpd:ℂ))*
    ((t:ℂ)+Complex.log (complexRegN z)-Complex.log (complexRegD d t z))

theorem complexRegN_real {s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    complexRegN (s:ℂ) = (kernelN s (initialNewtonProfile s):ℂ) := by
  unfold complexRegN kernelN
  rw [complexNewCenter_real hs]
  push_cast
  rfl

theorem complexRegD_real {d t s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    complexRegD d t (s:ℂ) = (kernelDminus d t s (initialNewtonProfile s):ℂ) := by
  unfold complexRegD kernelDminus
  rw [complexNewCenter_real hs]
  push_cast
  rfl

theorem complexRegTrace_analyticAt {z : ℂ} {d t Gpd : ℝ}
    (hG : AnalyticAt ℂ complexNewCenter z) (hN : complexRegN z∈Complex.slitPlane)
    (hD : complexRegD d t z∈Complex.slitPlane) :
    AnalyticAt ℂ (complexRegTrace d t Gpd) z := by
  have hc (x : ℂ) : AnalyticAt ℂ Complex.cos x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cos
  have hh (x : ℂ) : AnalyticAt ℂ Complex.cosh x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cosh
  have ha : AnalyticAt ℂ complexRegN z :=
    ((hh (complexNewCenter z)).comp hG).sub (hc z)
  have hShift : AnalyticAt ℂ (fun s : ℂ => (t:ℂ)-complexNewCenter s) z :=
    analyticAt_const.sub hG
  have hθ : AnalyticAt ℂ (fun s : ℂ => s-(d:ℂ)) z := analyticAt_id.sub analyticAt_const
  have hb : AnalyticAt ℂ (complexRegD d t) z :=
    ((hh ((t:ℂ)-complexNewCenter z)).comp (f := fun s => (t:ℂ)-complexNewCenter s) hShift).sub
      ((hc (z-(d:ℂ))).comp (f := fun s => s-(d:ℂ)) hθ)
  unfold complexRegTrace
  exact (((analyticAt_cexp (z:= -complexNewCenter z)).comp (f := fun s => -complexNewCenter s) hG.neg).mul
    (hG.deriv.sub analyticAt_const)).mul ((analyticAt_const.add (ha.clog hN)).sub (hb.clog hD))

theorem firstTrace_analyticAt {L t Gpd s : ℝ} (hL : L∈Icc (1:ℝ) (6/5))
    (hs : s∈Icc (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    AnalyticAt ℂ (complexRegTrace d t Gpd) (s:ℂ) := by
  intro d
  have hs' : s∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  have hb := firstTrace_regular_panel_log_lower (g:=initialNewtonProfile s) (t:=t) hL hs
  apply complexRegTrace_analyticAt (complexNewCenter_real_analyticAt hs')
  · rw [complexRegN_real hs']
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      change 0<kernelN s (initialNewtonProfile s)
      exact (by norm_num : (0:ℝ)<1/5).trans_le hb.1))
  · rw [complexRegD_real hs']
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      change 0<kernelDminus d t s (initialNewtonProfile s)
      exact (by norm_num : (0:ℝ)<1/20).trans_le hb.2))

#print axioms firstTrace_analyticAt
end VortexM2
