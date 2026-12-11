import VortexM2.ConcreteTraceGauss
import VortexM2.WideTraceDisc
import VortexM2.Gauss32CenteredError

open Set MeasureTheory Metric
namespace VortexM2

theorem firstRegularTrace_gauss_wide {L m : ℝ} (hL : L∈Ioc (1:ℝ) (6/5))
    (hm : m∈Icc (1+1/2048:ℝ) (2-1/2048)) :
    let d := Real.pi*Real.exp (1-L)
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let h : ℝ := 1/2048
    |(∫ s in m-h..m+h, realRegTrace d t p s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace d t p (m+h*(2*gauss32Node i-1)))| ≤ (2*h)*((8/2^64)*150000) := by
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
  have hh : 0<h := by norm_num [h]
  have hcell : Icc (m-h) (m+h)⊆Icc (1:ℝ) 2 := by
    intro x hx
    rcases hx with ⟨hx₁,hx₂⟩
    norm_num [h] at hx₁ hx₂
    exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hget (w : ℂ) (hw : w∈unitAnnulus) :
      AnalyticAt ℂ (complexRegTrace d t p) (panelJoukowski m h w) ∧
      ‖complexRegTrace d t p (panelJoukowski m h w)‖≤150000 := by
    have hw1 : (1/2:ℝ)≤‖w‖ := by
      simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw.2
    have hw2 : ‖w‖≤2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1
    apply firstTrace_wide_disc (show m∈Icc (1:ℝ) 2 from ⟨by linarith [hm.1],by linarith [hm.2]⟩) _ hd ht hp
    have hx := panelJoukowski_distance_exact_scale (m:=m) hh.le hw1 hw2
    exact (show dist (panelJoukowski m h w) (m:ℂ)≤1/1536 by
      norm_num [h] at hx ⊢
      exact hx.trans (by norm_num))
  have hA : AnalyticOnNhd ℂ (complexRegTrace d t p ∘ panelJoukowski m h) unitAnnulus := by
    intro w hw
    have hw₀ : w≠0 := by intro he; exact hw.2 (he.symm ▸ mem_ball_self (by norm_num))
    exact (hget w hw).1.comp (panelJoukowski_analyticAt hw₀)
  have H := realRegTrace_gauss_of_annulus hLc (d:=d) (by rfl) hh hcell hA (fun w hw => (hget w hw).2)
  exact H


#print axioms firstRegularTrace_gauss_wide
end VortexM2
