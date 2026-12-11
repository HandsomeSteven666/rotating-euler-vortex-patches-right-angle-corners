import VortexM2.RatObservationSlopeVariation

open Set MeasureTheory
namespace VortexM2

noncomputable def regularActualIntegral (d : ℝ) : ℝ :=
  ∫ s in (3/2-1/32768:ℝ)..(3/2+1/32768:ℝ),
    realRegTrace d (initialNewtonProfile d) (deriv initialNewtonProfile d) s

theorem regularTrace_continuousOn {d : ℝ} (hd : d∈Icc (5/2:ℝ) Real.pi) (t p : ℝ) :
    ContinuousOn (realRegTrace d t p) (Icc (1:ℝ) 2) := by
  intro s hs
  have hs' : s∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  have hN : complexRegN (s:ℂ)∈Complex.slitPlane := by
    rw [complexRegN_real hs']
    exact Complex.mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0:ℝ)<1/40).trans_le
      (regularLogN_lower hs (initialNewtonProfile s))))
  have hD : complexRegD d t (s:ℂ)∈Complex.slitPlane := by
    rw [complexRegD_real hs']
    exact Complex.mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0:ℝ)<1/40).trans_le
      (regularD_lower hs hd t (initialNewtonProfile s))))
  have hA := complexRegTrace_analyticAt (complexNewCenter_real_analyticAt hs') hN hD
    (Gpd:=p)
  exact (Complex.continuous_re.continuousAt.comp
    (hA.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt

theorem regularActualIntegral_lipschitz {d₁ d₂ : ℝ} (h₁ : d₁∈Ico (5/2:ℝ) Real.pi)
    (h₂ : d₂∈Ico (5/2:ℝ) Real.pi) : |regularActualIntegral d₂-regularActualIntegral d₁|≤10*|d₂-d₁| := by
  let a : ℝ := 3/2-1/32768
  let b : ℝ := 3/2+1/32768
  have hab : a≤b := by norm_num [a,b]
  have hS : Icc a b⊆Icc (1:ℝ) 2 := by
    intro s hs
    exact ⟨by linarith [hs.1,show (1:ℝ)≤a by norm_num [a]],by linarith [hs.2,show b≤2 by norm_num [b]]⟩
  have h₁c : d₁∈Icc (5/2:ℝ) Real.pi := ⟨h₁.1,h₁.2.le⟩
  have h₂c : d₂∈Icc (5/2:ℝ) Real.pi := ⟨h₂.1,h₂.2.le⟩
  let F₁ := realRegTrace d₁ (initialNewtonProfile d₁) (deriv initialNewtonProfile d₁)
  let F₂ := realRegTrace d₂ (initialNewtonProfile d₂) (deriv initialNewtonProfile d₂)
  have hI₁ : IntervalIntegrable F₁ volume a b :=
    ((regularTrace_continuousOn h₁c _ _).mono hS).intervalIntegrable_of_Icc hab
  have hI₂ : IntervalIntegrable F₂ volume a b :=
    ((regularTrace_continuousOn h₂c _ _).mono hS).intervalIntegrable_of_Icc hab
  have hG := newCenter_goodProfile 0 (by simp [radius])
  have h₁' : d₁∈Ioc (0:ℝ) Real.pi := ⟨by linarith [h₁.1],h₁.2.le⟩
  have ht : |initialNewtonProfile d₁|≤16 := by
    rw [abs_of_nonneg (hG.nonneg d₁ h₁')]
    have ht := hG.cap d₁ h₁'
    change initialNewtonProfile d₁≤5*Real.pi at ht
    linarith [Real.pi_lt_d2]
  have hp := initial_real_slope_bound (d:=d₂) ⟨by linarith [h₂.1],h₂.2⟩
  let C := (156816:ℝ)*|d₂-d₁|
  have hh (s : ℝ) (hs : s∈uIoc a b) : ‖F₂ s-F₁ s‖≤C := by
    rw [uIoc_of_le hab] at hs
    have H := regularTrace_variation (t₂:=initialNewtonProfile d₂) (p₁:=deriv initialNewtonProfile d₁) (hS ⟨hs.1.le,hs.2⟩) h₁c h₂c ht hp
    have hT := regularInitialHeight_lipschitz h₁ h₂
    have hP := regularInitialSlope_lipschitz h₁ h₂
    rw [Real.norm_eq_abs]
    exact H.trans (by unfold C; linarith only [hT,hP])
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [intervalIntegral.integral_sub hI₂ hI₁,Real.norm_eq_abs,
    show |b-a|=(1/16384:ℝ) by norm_num [a,b]] at he
  exact he.trans (by unfold C; nlinarith [abs_nonneg (d₂-d₁)])

#print axioms regularActualIntegral_lipschitz

def sampledContinuumGrid : RatInterval :=
  sampledIntegralGrid.widen (1/10^11)

theorem sampledContinuumGrid_sound {d : ℝ} (hd : d∈Ico (5/2:ℝ) Real.pi)
    (hNear : |d-firstObservationPoint|≤1/10^12) :
    sampledContinuumGrid.Encloses (regularActualIntegral d) := by
  have hL : (11/10:ℝ)∈Icc (1:ℝ) (6/5) := by norm_num
  have hD := firstObservation_d_range hL
  have he : Real.pi*Real.exp (1-(11/10:ℝ))=firstObservationPoint := by norm_num [firstObservationPoint]
  rw [he] at hD
  have hc : firstObservationPoint∈Ico (5/2:ℝ) Real.pi :=
    ⟨hD.1,firstObservationPoint_range.2⟩
  have H := regularActualIntegral_lipschitz hc hd
  have H0 : sampledIntegralGrid.Encloses (regularActualIntegral firstObservationPoint) :=
    sampledIntegralGrid_checked
  apply RatInterval.encloses_widen H0
  push_cast
  exact H.trans (by linarith)

#print axioms sampledContinuumGrid_sound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem firstObservationGrid_coarse :
    (14/5:ℚ)≤firstObservationGrid.lo ∧ firstObservationGrid.hi≤29/10 := by decide +kernel

theorem sampledContinuumGrid_whole_band {d : ℝ} (hNear : |d-firstObservationPoint|≤1/10^12) :
    sampledContinuumGrid.Encloses (regularActualIntegral d) := by
  have hL := (Rat.cast_le (K:=ℝ)).mpr firstObservationGrid_coarse.1
  have hH := (Rat.cast_le (K:=ℝ)).mpr firstObservationGrid_coarse.2
  push_cast at hL hH
  have h0 := hL.trans firstObservationGrid_sound.1
  have h1 := firstObservationGrid_sound.2.trans hH
  have hh := abs_le.mp hNear
  exact sampledContinuumGrid_sound ⟨by linarith [hh.1,h0],by linarith [hh.2,h1,Real.pi_gt_d2]⟩ hNear

#print axioms sampledContinuumGrid_whole_band
end VortexM2
