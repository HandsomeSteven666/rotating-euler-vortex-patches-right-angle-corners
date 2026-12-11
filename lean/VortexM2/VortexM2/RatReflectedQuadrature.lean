import VortexM2.RatReflectedTrace

open Set Finset MeasureTheory Metric
namespace VortexM2
open RatInterval

theorem reflectedRegularTrace_gauss_short {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5)) :
    let d := Real.pi*Real.exp (1-L)
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let m : ℝ := 3/2
    let h : ℝ := 1/32768
    |(∫ s in m-h..m+h, realRegTrace (2*Real.pi-d) t (-p) s) -
        (2*h)*(∑ i : Fin 32, gauss32Weight i*
          realRegTrace (2*Real.pi-d) t (-p) (m+h*(2*gauss32Node i-1)))| ≤ (2*h)*((8/2^64)*150000) := by
  intro d t p m h
  have hm : m∈Icc (1+1/2048:ℝ) (2-1/2048) := by norm_num [m]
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
    apply widenedTrace_wide_disc (show m∈Icc (1:ℝ) 2 by norm_num [m]) _ hshift ht hp'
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



def reflectedSourceContributionGrid (i : Fin 32) : RatInterval :=
  mulGrid 96 (point (1/16384)) (mulGrid 96 (gaussWeightGrid i) (reflectedNumericTrace i))

noncomputable def reflectedSampledTrace (s : ℝ) : ℝ :=
  -realRegTrace (2*Real.pi-firstObservationPoint) (initialNewtonProfile firstObservationPoint)
    (-deriv initialNewtonProfile firstObservationPoint) s

noncomputable def reflectedSampledIntegral : ℝ :=
  ∫ s in (3/2-1/32768:ℝ)..(3/2+1/32768:ℝ), reflectedSampledTrace s

def reflectedSampledQuadGrid : RatInterval :=
  sumGrid 96 (fun k => if hk : k<32 then reflectedSourceContributionGrid ⟨k,hk⟩ else point 0) 32

def reflectedSampledIntegralGrid : RatInterval := reflectedSampledQuadGrid.widen (1/10^17)

theorem reflectedSourceContribution_sound (i : Fin 32) (h : SourceTraceConditions i) (hr : reflectedConditions i) :
    (reflectedSourceContributionGrid i).Encloses ((1/16384:ℝ)*(gauss32Weight i*reflectedSampledTrace (firstSourceNode i))) :=
  encloses_mulGrid (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using encloses_point (1/16384))
    (encloses_mulGrid (gaussWeightGrid_sound i) (reflectedNumericTrace_sound i h hr) 96) 96

theorem reflectedSampledQuadGrid_sound (h : ∀ i : Fin 32, SourceTraceConditions i) (hr : ∀ i : Fin 32, reflectedConditions i) :
    reflectedSampledQuadGrid.Encloses ((1/16384:ℝ) * ∑ i : Fin 32, gauss32Weight i*reflectedSampledTrace (firstSourceNode i)) := by
  rw [Finset.mul_sum]
  rw [Finset.sum_fin_eq_sum_range]
  unfold reflectedSampledQuadGrid
  apply encloses_sumGrid
  intro k hk
  simpa only [dif_pos hk] using reflectedSourceContribution_sound ⟨k,hk⟩ (h _) (hr _)

theorem reflectedSampledIntegral_error :
    |reflectedSampledIntegral-(1/16384:ℝ) * ∑ i : Fin 32, gauss32Weight i*reflectedSampledTrace (firstSourceNode i)|≤1/10^17 := by
  have hL : (11/10:ℝ) ∈ Ioc (1:ℝ) (6/5) := by norm_num
  have h := reflectedRegularTrace_gauss_short hL
  dsimp at h
  have he : Real.pi*Real.exp (1-(11/10:ℝ))=firstObservationPoint := by norm_num [firstObservationPoint]
  rw [he,show (2:ℝ)*(1/32768)=1/16384 by norm_num] at h
  have hlim := h.trans (by norm_num : (1/16384:ℝ)*((8/2^64)*150000)≤1/10^17)
  simp only [reflectedSampledTrace,reflectedSampledIntegral,firstSourceNode,intervalIntegral.integral_neg,
    mul_neg,Finset.sum_neg_distrib,neg_sub_neg,abs_sub_comm]
  simpa only [abs_sub_comm] using hlim

theorem reflectedSampledIntegralGrid_sound (h : ∀ i : Fin 32, SourceTraceConditions i) (hr : ∀ i : Fin 32, reflectedConditions i) :
    reflectedSampledIntegralGrid.Encloses reflectedSampledIntegral := by
  apply encloses_widen (reflectedSampledQuadGrid_sound h hr)
  push_cast
  exact reflectedSampledIntegral_error

#print axioms reflectedSampledIntegralGrid_sound
end VortexM2

