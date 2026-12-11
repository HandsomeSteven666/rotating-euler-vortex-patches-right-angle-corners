import VortexM2.FirstActualGaussEnclosure
import VortexM2.ConcreteTraceDisc

open Set MeasureTheory Metric
namespace VortexM2

theorem realRegTrace_gauss_of_annulus {L d t Gpd m h M : ℝ}
    (hL : L∈Icc (1:ℝ) (6/5)) (hd : d = Real.pi*Real.exp (1-L)) (hh : h>0)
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
  have hc : ContinuousOn f (Icc (1:ℝ) 2) := by
    intro s hs
    exact (Complex.continuous_re.continuousAt.comp
      (((hd.symm ▸ firstTrace_analyticAt (t:=t) (Gpd:=Gpd) hL hs : AnalyticAt ℂ (complexRegTrace d t Gpd) (s:ℂ)).continuousAt).comp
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
  rw [hScale,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*h)]
  exact hE'


theorem firstRegularTrace_gauss_concrete {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5)) :
    let d := Real.pi*Real.exp (1-L)
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let m : ℝ := 3/2
    let h : ℝ := 1/32768
    |(∫ s in m-h..m+h, realRegTrace d t p s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace d t p (m+h*(2*gauss32Node i-1)))| ≤ 1/10^17 := by
  intro d t p m h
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
  have hh : 0<h := by norm_num [h]
  have hcell : Icc (m-h) (m+h)⊆Icc (1:ℝ) 2 := by
    intro x hx
    rcases hx with ⟨hx₁,hx₂⟩
    norm_num [m,h] at hx₁ hx₂
    exact ⟨by linarith,by linarith⟩
  have hget (w : ℂ) (hw : w∈unitAnnulus) :
      AnalyticAt ℂ (complexRegTrace d t p) (panelJoukowski m h w) ∧
      ‖complexRegTrace d t p (panelJoukowski m h w)‖≤100000 := by
    have hw1 : (1/2:ℝ)≤‖w‖ := by
      simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw.2
    have hw2 : ‖w‖≤2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1
    apply firstTrace_concrete_disc _ hd ht hp
    have hx := panelJoukowski_distance (m:=m) hh.le hw1 hw2
    exact (show dist (panelJoukowski m h w) (3/2:ℂ)≤1/16384 by
      norm_num [m,h] at hx
      exact hx)
  have hA : AnalyticOnNhd ℂ (complexRegTrace d t p ∘ panelJoukowski m h) unitAnnulus := by
    intro w hw
    have hw₀ : w≠0 := by intro he; exact hw.2 (he.symm ▸ mem_ball_self (by norm_num))
    exact (hget w hw).1.comp (panelJoukowski_analyticAt hw₀)
  have H := realRegTrace_gauss_of_annulus hLc (d:=d) (by rfl) hh hcell hA (fun w hw => (hget w hw).2)
  exact H.trans (by norm_num [h])

#print axioms firstRegularTrace_gauss_concrete
end VortexM2
