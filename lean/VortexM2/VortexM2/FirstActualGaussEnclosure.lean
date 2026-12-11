import VortexM2.Gauss32AnalyticError

open Set MeasureTheory
namespace VortexM2

noncomputable def realRegTrace (d t Gpd s : ℝ) : ℝ :=
  (complexRegTrace d t Gpd (s:ℂ)).re

theorem firstRegularTrace_gauss_exists {L t Gpd m : ℝ}
    (hL : L∈Icc (1:ℝ) (6/5)) (hm : m∈Ioo (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    ∃ h>0, ∃ M, Icc (m-h) (m+h)⊆Icc (1:ℝ) 2 ∧
      |(∫ s in m-h..m+h, realRegTrace d t Gpd s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace d t Gpd (m+h*(2*gauss32Node i-1)))| ≤ (2*h)*((8/2^64)*M) := by
  intro d
  obtain ⟨h,hh,M,hcell,hA,hM⟩ := firstRegularTrace_annulus_exists (t:=t) (Gpd:=Gpd) hL hm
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
  have hc : ContinuousOn f (Icc (1:ℝ) 2) := by
    intro s hs
    exact (Complex.continuous_re.continuousAt.comp
      (((firstTrace_analyticAt (t:=t) (Gpd:=Gpd) hL hs).continuousAt).comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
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
  refine ⟨h,hh,M,hcell,?_⟩
  rw [hScale,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*h)]
  exact hE'

#print axioms firstRegularTrace_gauss_exists
end VortexM2
