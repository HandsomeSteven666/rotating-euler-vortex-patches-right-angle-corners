import VortexM2.DampedResidualBarrier

namespace VortexM2
open Set

noncomputable def observerWeight (x : ℝ) : ℝ := 1 + Real.log Real.pi - x

theorem observerWeight_eq_endpoint (x : ℝ) :
    observerWeight x = endpointWeight (Real.exp x) := by
  unfold observerWeight endpointWeight
  rw [Real.log_div Real.pi_ne_zero (Real.exp_pos x).ne',Real.log_exp]
  ring

noncomputable def observerResidual (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  H (Real.exp x) / ((Real.exp x)^2 * observerWeight x)

theorem observerResidual_derivative_of_trace
    {H : ℝ → ℝ} {x C Gp : ℝ} (hL : 0 < observerWeight x)
    (hh : HasDerivAt H (C-Gp*H (Real.exp x)) (Real.exp x)) :
    HasDerivAt (observerResidual H)
      (C/(Real.exp x*observerWeight x) -
        (2-(observerWeight x)⁻¹+Real.exp x*Gp)*observerResidual H x) x := by
  have hNum := hh.comp x (Real.hasDerivAt_exp x)
  have hL' : HasDerivAt observerWeight (-1) x := by
    simpa only [observerWeight,id,zero_sub] using
      (hasDerivAt_const (x:=x) (1 + Real.log Real.pi)).sub (hasDerivAt_id x)
  have hDen := ((Real.hasDerivAt_exp x).pow 2).mul hL'
  have hDnz : (Real.exp x)^2 * observerWeight x ≠ 0 := (mul_pos (sq_pos_of_pos (Real.exp_pos x)) hL).ne'
  have hq := hNum.div hDen hDnz
  convert hq using 1
  unfold observerResidual
  field_simp [hL.ne', (Real.exp_pos x).ne']
  ring

theorem observer_damping_ge_one {x Gp : ℝ} (hL : 1 ≤ observerWeight x) (hGp : 0 ≤ Gp) :
    1 ≤ 2-(observerWeight x)⁻¹+Real.exp x*Gp := by
  have hInv := inv_le_one_of_one_le₀ hL
  linarith [mul_nonneg (Real.exp_pos x).le hGp]

#print axioms observerResidual_derivative_of_trace
#print axioms observer_damping_ge_one
end VortexM2

namespace VortexM2
open Set Filter
open scoped Topology

noncomputable def safeObserverResidual (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  H (Real.exp x) / ((Real.exp x)^2 * max 1 (observerWeight x))

theorem safeObserverResidual_continuous {H : ℝ → ℝ} (hH : Continuous H) :
    Continuous (safeObserverResidual H) := by
  have hW : Continuous observerWeight := continuous_const.sub continuous_id
  exact (hH.comp Real.continuous_exp).div ((Real.continuous_exp.pow 2).mul
    (continuous_const.max hW)) (fun x => mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne')
      (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))))

theorem observerWeight_ge_one {x : ℝ} (hx : x ≤ Real.log Real.pi) : 1 ≤ observerWeight x := by
  unfold observerWeight
  linarith

theorem safeObserverResidual_eq {H : ℝ → ℝ} {x : ℝ} (hx : x ≤ Real.log Real.pi) :
    safeObserverResidual H x = observerResidual H x := by
  simp only [safeObserverResidual,observerResidual,max_eq_right (observerWeight_ge_one hx)]

theorem residual_bound_on_interval_of_trace
    {H C Gp : ℝ → ℝ} {d0 B : ℝ} (hd0 : 0 < d0) (hB : 0 ≤ B) (hH : Continuous H)
    (hTr : ∀ d∈Ioo d0 Real.pi, HasDerivAt H (C d-Gp d*H d) d)
    (hGp : ∀ d∈Ioo d0 Real.pi, 0 ≤ Gp d)
    (hC : ∀ d∈Ioo d0 Real.pi, |C d/(d*endpointWeight d)| ≤ B)
    (hStart : |H d0/(d0^2*endpointWeight d0)| ≤ B) :
    ∀ d∈Icc d0 Real.pi, |H d/(d^2*endpointWeight d)| ≤ B := by
  let F := safeObserverResidual H
  let g := fun x => C (Real.exp x)/(Real.exp x*observerWeight x)
  let k := fun x => 2-(observerWeight x)⁻¹+Real.exp x*Gp (Real.exp x)
  intro d hd
  have hdp : 0 < d := hd0.trans_le hd.1
  have hld : Real.log d∈Icc (Real.log d0) (Real.log Real.pi) :=
    ⟨Real.log_le_log hd0 hd.1, Real.log_le_log hdp hd.2⟩
  have hdom (x : ℝ) (hx : x∈Ioo (Real.log d0) (Real.log Real.pi)) :
      Real.exp x∈Ioo d0 Real.pi := by
    exact ⟨by rw [←Real.exp_log hd0]; exact Real.exp_lt_exp.mpr hx.1,
      by rw [←Real.exp_log Real.pi_pos]; exact Real.exp_lt_exp.mpr hx.2⟩
  have hbase : |F (Real.log d0)| ≤ B := by
    have hlog := Real.log_le_log hd0 (hd.1.trans hd.2)
    simpa only [F,safeObserverResidual_eq hlog,observerResidual,observerWeight_eq_endpoint,
      Real.exp_log hd0] using hStart
  have hD (x : ℝ) (hx : x∈Ioo (Real.log d0) (Real.log Real.pi)) :
      HasDerivAt F (g x-k x*F x) x := by
    have h := observerResidual_derivative_of_trace
      (zero_lt_one.trans_le (observerWeight_ge_one hx.2.le)) (hTr _ (hdom x hx))
    have hEq : F =ᶠ[𝓝 x] observerResidual H := by
      filter_upwards [eventually_lt_nhds hx.2] with y hy
      exact safeObserverResidual_eq hy.le
    have hh := h.congr_of_eventuallyEq hEq
    change HasDerivAt F (g x-k x*F x) x
    rwa [show F x = observerResidual H x from safeObserverResidual_eq hx.2.le]
  have hK (x : ℝ) (hx : x∈Ioo (Real.log d0) (Real.log Real.pi)) : 1 ≤ k x :=
    observer_damping_ge_one (observerWeight_ge_one hx.2.le) (hGp _ (hdom x hx))
  have hG (x : ℝ) (hx : x∈Ioo (Real.log d0) (Real.log Real.pi)) : |g x| ≤ B := by
    simpa only [g,observerWeight_eq_endpoint] using hC _ (hdom x hx)
  have hb := damped_scalar_abs_bound hB (safeObserverResidual_continuous hH) hD hK hG hbase
    (Real.log d) hld
  simpa only [F,safeObserverResidual_eq hld.2,observerResidual,observerWeight_eq_endpoint,
    Real.exp_log hdp] using hb

#print axioms residual_bound_on_interval_of_trace
end VortexM2
