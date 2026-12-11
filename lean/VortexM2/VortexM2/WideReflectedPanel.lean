import VortexM2.WideReflectedTrace

open Set Finset MeasureTheory Metric
namespace VortexM2

theorem reflected_reg_trace_eq_exp_log {s d t p : ℝ} (hs : s∈Icc (1:ℝ) 2) :
    -realRegTrace (2*Real.pi-d) t (-p) s =
      Real.exp (-initialNewtonProfile s)*(-deriv initialNewtonProfile s-p)*
        (t+(Real.log (kernelN s (initialNewtonProfile s))-
          Real.log (kernelDplus d t s (initialNewtonProfile s)))) := by
  have hs' : s∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  have hN : 0≤kernelN s (initialNewtonProfile s) := by
    exact sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  have hD : 0≤kernelDminus (2*Real.pi-d) t s (initialNewtonProfile s) := by
    exact sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  have hD' : kernelDminus (2*Real.pi-d) t s (initialNewtonProfile s) =
      kernelDplus d t s (initialNewtonProfile s) := by
    unfold kernelDminus kernelDplus
    rw [show s-(2*Real.pi-d)=s+d-2*Real.pi by ring,Real.cos_sub_two_pi]
  rw [realRegTrace_eq_exp_log hs' hN hD,hD']
  ring

noncomputable def reflectedTraceAtL (L : ℝ) : ℝ→ℝ :=
  let d:=Real.pi*Real.exp (1-L)
  realRegTrace (2*Real.pi-d) (initialNewtonProfile d) (-deriv initialNewtonProfile d)

noncomputable def wideReflectedCellGauss (L : ℝ) (k : ℕ) : ℝ :=
  (1/1024:ℝ)*(∑ i : Fin 32,gauss32Weight i*
    reflectedTraceAtL L (wideMidpoint k+(1/2048:ℝ)*(2*gauss32Node i-1)))

noncomputable def wideReflectedGauss (L : ℝ) : ℝ :=
  (Finset.range 1024).sum (wideReflectedCellGauss L)

theorem wideReflectedCellGauss_error {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5))
    {k : ℕ} (hk : k<1024) :
    |(∫ s in wideBoundary k..wideBoundary (k+1), reflectedTraceAtL L s)-wideReflectedCellGauss L k|≤
      (1/1024:ℝ)*((8/2^64)*150000) := by
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
  have hk1 : (k:ℝ)≤1023 := by exact_mod_cast Nat.le_of_lt_succ hk
  have hm : wideMidpoint k∈Icc (1+1/2048:ℝ) (2-1/2048) := by
    unfold wideMidpoint
    exact ⟨by linarith,by linarith⟩
  have H := reflectedRegularTrace_gauss_wide hL hm
  dsimp at H
  have h1 : wideMidpoint k-1/2048=wideBoundary k := by unfold wideMidpoint wideBoundary; ring
  have h2 : wideMidpoint k+1/2048=wideBoundary (k+1) := by unfold wideMidpoint wideBoundary; push_cast; ring
  rw [h1,h2,show (2:ℝ)*(1/2048)=1/1024 by norm_num] at H
  exact H

theorem wideReflectedGauss_error {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5)) :
    |(∫ s in (1:ℝ)..(2:ℝ), reflectedTraceAtL L s)-wideReflectedGauss L|≤7/10^14 := by
  have hd := firstObservation_d_range (show L∈Icc (1:ℝ) (6/5) from ⟨hL.1.le,hL.2⟩)
  have hshift : 2*Real.pi-(Real.pi*Real.exp (1-L))∈Icc (5/2:ℝ) 4 :=
    ⟨by linarith [hd.2,Real.pi_gt_d2],by linarith [hd.1,Real.pi_lt_d2]⟩
  have hp0 : Real.pi*Real.exp (1-L)∈Ioo (0:ℝ) Real.pi := by
    refine ⟨by positivity,?_⟩
    have hl : Real.exp (1-L)<1 := by
      calc
        Real.exp (1-L) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [hL.1])
        _ = 1 := Real.exp_zero
    simpa using mul_lt_mul_of_pos_left hl Real.pi_pos
  have hp := initial_real_slope_bound hp0
  have hg := newCenter_goodProfile 0 (by simp [radius])
  have hw : Real.pi*Real.exp (1-L)∈Ioc (0:ℝ) Real.pi := ⟨hp0.1,hp0.2.le⟩
  have ht : |initialNewtonProfile (Real.pi*Real.exp (1-L))|≤16 := by
    rw [abs_of_nonneg (hg.nonneg _ hw)]
    linarith [hg.cap _ hw,Real.pi_lt_d2]
  have hc : ContinuousOn (reflectedTraceAtL L) (Icc (1:ℝ) 2) := by
    intro s hs
    unfold reflectedTraceAtL
    have hp' : |-deriv initialNewtonProfile (Real.pi*Real.exp (1-L))|≤22 := by
      simpa only [abs_neg] using hp
    have ha := (widenedTrace_wide_disc hs (z:=(s:ℂ))
      (mem_closedBall_self (by norm_num)) hshift ht hp').1
    exact (Complex.continuous_re.continuousAt.comp
      (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hi (k : ℕ) (hk : k<1024) :
      IntervalIntegrable (reflectedTraceAtL L) volume (wideBoundary k) (wideBoundary (k+1)) := by
    have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
    have hk1 : (k:ℝ)≤1023 := by exact_mod_cast Nat.le_of_lt_succ hk
    have hm : wideBoundary k≤wideBoundary (k+1) := by unfold wideBoundary; push_cast; linarith
    apply ContinuousOn.intervalIntegrable_of_Icc hm
    apply hc.mono
    intro s hs
    have hl := hs.1
    have hh := hs.2
    unfold wideBoundary at hl hh
    push_cast at hh
    exact ⟨by linarith,by linarith⟩
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  have hf : wideBoundary 0=1 := by norm_num [wideBoundary]
  have hg : wideBoundary 1024=2 := by norm_num [wideBoundary]
  rw [hf,hg] at he
  rw [←he,wideReflectedGauss,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈Finset.range 1024, (1/1024:ℝ)*((8/2^64)*150000) :=
      Finset.sum_le_sum fun i hi => wideReflectedCellGauss_error hL (Finset.mem_range.mp hi)
    _ ≤ _ := by norm_num [Finset.sum_const]

theorem signedWideReflectedGauss_error {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5)) :
    |(∫ s in (1:ℝ)..(2:ℝ), -reflectedTraceAtL L s)-(-wideReflectedGauss L)|≤7/10^14 := by
  rw [intervalIntegral.integral_neg,neg_sub_neg,abs_sub_comm]
  exact wideReflectedGauss_error hL

#print axioms signedWideReflectedGauss_error
#print axioms reflected_reg_trace_eq_exp_log
#print axioms wideReflectedGauss_error
end VortexM2

