import VortexM2.FarIntegral

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

noncomputable def farResidualConstant : ℝ :=
  20*(Real.pi+5*Real.pi^2/2)*Real.pi + (5/4)*farTaylorConstant

theorem farTaylorConstant_nonneg : 0 ≤ farTaylorConstant := by unfold farTaylorConstant; positivity
theorem kernelUyCap_nonneg : 0 ≤ kernelUyCap := by unfold kernelUyCap; positivity

theorem far_integral_from_envelope {J₀ : ℝ → ℝ} {d t : ℝ}
    (hd : 0 < d) (hdπ : 4*d ≤ Real.pi)
    (hi' : IntervalIntegrable J₀ volume (4*d) Real.pi)
    (hpt : ∀ s ∈ Ioc (4*d) Real.pi, |J₀ s| ≤ (5*s)*farWeightedEnvelope s d t) :
    |∫ s in (4*d)..Real.pi, J₀ s| ≤
      (5*kernelUyCap)*|d^2-t^2| * Real.log (Real.pi/(4*d)) + farResidualConstant*d^2 := by
  let a := 4*d
  let A := (5*kernelUyCap)*|d^2-t^2|
  let B := 20*d^2*(Real.pi+5*Real.pi^2/2)
  let C := 5*farTaylorConstant*d^3
  let J (s : ℝ) := A*s⁻¹+B+C*(s^2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have h₁ : ContinuousOn (fun s : ℝ => s⁻¹) (Icc a Real.pi) :=
    continuousOn_id.inv₀ (fun s hs => (ha.trans_le hs.1).ne')
  have h₂ : ContinuousOn (fun s : ℝ => (s^2)⁻¹) (Icc a Real.pi) :=
    (continuousOn_id.pow 2).inv₀ (fun s hs => pow_ne_zero _ (ha.trans_le hs.1).ne')
  have h₁i := h₁.intervalIntegrable_of_Icc hdπ (μ := volume)
  have h₂i := h₂.intervalIntegrable_of_Icc hdπ (μ := volume)
  have hAi := h₁i.const_mul A
  have hCi := h₂i.const_mul C
  have hBi : IntervalIntegrable (fun _ : ℝ => B) volume a Real.pi := continuous_const.intervalIntegrable _ _
  have hJi : IntervalIntegrable J volume a Real.pi := (hAi.add hBi).add hCi
  have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := J₀) hdπ
  have hm : (∫ s in a..Real.pi, |J₀ s|) ≤ ∫ s in a..Real.pi, J s := by
    rw [intervalIntegral.integral_of_le (show a ≤ Real.pi from hdπ),
      intervalIntegral.integral_of_le (show a ≤ Real.pi from hdπ)]
    apply integral_mono_ae hi'.abs.1 hJi.1
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a Real.pi)
      measurableSet_Ioc] with s hs
    have hs0 := ha.trans hs.1
    have hh := hpt s hs
    have he : (5*s)*farWeightedEnvelope s d t =
        A*s⁻¹+20*d^2*(s+5*Real.pi^2/2)+C*(s^2)⁻¹ := by
      unfold farWeightedEnvelope A C
      field_simp [hs0.ne']
      ring
    rw [he] at hh
    exact hh.trans (by
      dsimp [J,B]
      gcongr
      exact hs.2)
  have hsubst (s : ℝ) (hs : s ∈ uIcc a Real.pi) :
      HasDerivAt (fun x => -x⁻¹) ((s^2)⁻¹) s := by
    rw [uIcc_of_le hdπ] at hs
    have hv := (hasDerivAt_inv (ha.trans_le hs.1).ne').neg
    simpa only [neg_neg] using hv
  have hInt₂ : (∫ s in a..Real.pi, (s^2)⁻¹) = a⁻¹-Real.pi⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsubst h₂i]
    ring
  have hCalc : (∫ s in a..Real.pi, J s) =
      A*Real.log (Real.pi/a)+(Real.pi-a)*B+C*(a⁻¹-Real.pi⁻¹) := by
    unfold J
    rw [intervalIntegral.integral_add (hAi.add hBi) hCi,
      intervalIntegral.integral_add hAi hBi, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha Real.pi_pos,
      show (∫ s in a..Real.pi, C*(s^2)⁻¹) = C*(∫ s in a..Real.pi,(s^2)⁻¹)
        from intervalIntegral.integral_const_mul C _, hInt₂]
    rfl
  rw [hCalc] at hm
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) farTaylorConstant_nonneg) (pow_nonneg hd.le 3)
  have hBnd := mul_le_mul_of_nonneg_right (sub_le_self Real.pi ha.le) hB0
  have hCnd := mul_le_mul_of_nonneg_left (sub_le_self a⁻¹ (inv_nonneg.mpr Real.pi_pos.le)) hC0
  have hCeq : C*a⁻¹ = (5/4)*farTaylorConstant*d^2 := by
    dsimp [C,a]
    field_simp [hd.ne']
    ring
  rw [hCeq] at hCnd
  apply h.trans (hm.trans ?_)
  change A*Real.log (Real.pi/a)+(Real.pi-a)*B+C*(a⁻¹-Real.pi⁻¹) ≤
    A*Real.log (Real.pi/a)+farResidualConstant*d^2
  unfold farResidualConstant
  dsimp only [B] at hBnd ⊢
  linarith only [hBnd,hCnd]

theorem far_integral_endpoint_bound {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : 0 < d) (hdπ : 4*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s) :
    |∫ s in (4*d)..Real.pi, innerResidual d s (G s) t| ≤
      (5*kernelUyCap)*|d^2-t^2| *Real.log (Real.pi/(4*d)) + farResidualConstant*d^2 := by
  have hi : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume 0 Real.pi :=
    (corrected_subgraph_fubini hG hd.le (by linarith) ht0 hY h0 hcap).1
  have hi' : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdπ]
    exact hi.1.mono_set (Ioc_subset_Ioc_left (by positivity))
  exact far_integral_from_envelope hd hdπ hi' (fun s hs => by
    have hs0 : 0 < s := by linarith [hs.1]
    have hs' : s ∈ Ioc (0:ℝ) Real.pi := ⟨hs0,hs.2⟩
    exact far_inner_envelope hs0 hs.2 hd hs.1.le ht0 ht (h0 s hs') (hcone s hs'))


noncomputable def endpointResidualConstant : ℝ :=
  20*(∫ s in (0:ℝ)..4, nearWEnvelope s)+16*nearAngularCap+farResidualConstant

theorem endpointResidualConstant_nonneg : 0 ≤ endpointResidualConstant := by
  have h : 0 ≤ ∫ s in (0:ℝ)..4, nearWEnvelope s :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s _ => nearWEnvelope_nonneg s)
  unfold endpointResidualConstant nearAngularCap farResidualConstant
  have := farTaylorConstant_nonneg
  positivity

theorem unnormalized_residual_endpoint_bound {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s) :
    |unnormalizedResidual G d t| ≤ (1/(4*Real.pi))*
      ((5*kernelUyCap)*|d^2-t^2| * Real.log (Real.pi/(4*d))+endpointResidualConstant*d^2) := by
  let J := fun s => innerResidual d s (G s) t
  have h4 : 4*d ≤ Real.pi := by linarith
  have hi : IntervalIntegrable J volume 0 Real.pi :=
    (corrected_subgraph_fubini hG hd.le (by linarith) ht0 hY h0 hcap).1
  have hi1 : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤4*d)]
    exact hi.1.mono_set (Ioc_subset_Ioc_right h4)
  have hi2 : IntervalIntegrable J volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hi.1.mono_set (Ioc_subset_Ioc_left (by positivity : (0:ℝ)≤4*d))
  have hn := near_integral_O_d_squared hG hd hdπ ht0 ht hY h0 hcap hcone
  have hf := far_integral_endpoint_bound hG hd h4 ht0 ht hY h0 hcap hcone
  change |(1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, J s)| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, abs_mul, abs_of_nonneg (by positivity : 0≤1/(4*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  change |∫ s in (0:ℝ)..(4*d), J s| ≤ _ at hn
  change |∫ s in (4*d)..Real.pi, J s| ≤ _ at hf
  refine (add_le_add hn hf).trans_eq ?_
  unfold endpointResidualConstant
  ring

theorem normalize_any_endpoint_bound {F d t : ℝ}
    (hd : 0 < d) (hdπ : 5*d ≤ Real.pi)
    (h : |F| ≤ (1/(4*Real.pi))*
      ((5*kernelUyCap)*|d^2-t^2| * Real.log (Real.pi/(4*d))+endpointResidualConstant*d^2)) :
    |F/(d^2*endpointWeight d)| ≤
      (1/(4*Real.pi))*((5*kernelUyCap)*|1-(t/d)^2|+endpointResidualConstant/(endpointWeight d)) := by
  have hd' : d ≤ Real.pi := by linarith
  have hL := endpointWeight_ge_one (⟨d,hd.le,hd'⟩ : PhaseInterval) hd
  have hLp : 0 < endpointWeight d := zero_lt_one.trans_le hL
  have h4 : 0 < 4*d := by positivity
  have hlog : Real.log (Real.pi/(4*d)) ≤ endpointWeight d := by
    have hu : Real.pi/(4*d) ≤ Real.pi/d :=
      div_le_div_of_nonneg_left Real.pi_pos.le hd (by linarith)
    have h := Real.log_le_log (div_pos Real.pi_pos h4) hu
    unfold endpointWeight
    linarith
  rw [abs_div, abs_of_pos (show 0 < d^2*endpointWeight d by positivity)]
  apply (div_le_iff₀ (show 0 < d^2*endpointWeight d by positivity)).mpr
  refine h.trans ?_
  have hs : |d^2-t^2| = d^2*|1-(t/d)^2| := by
    rw [← abs_of_pos (pow_pos hd 2), ← abs_mul]
    congr 1
    field_simp [hd.ne']
  have hA : 0 ≤ (5*kernelUyCap)*|d^2-t^2| := by have := kernelUyCap_nonneg; positivity
  have hm := mul_le_mul_of_nonneg_left hlog hA
  rw [hs] at hm
  rw [hs]
  have he :
      (1/(4*Real.pi))*((5*kernelUyCap)*|1-(t/d)^2|+endpointResidualConstant/(endpointWeight d))*
        (d^2*endpointWeight d) =
       (1/(4*Real.pi))*((5*kernelUyCap)*(d^2*|1-(t/d)^2|)*endpointWeight d+endpointResidualConstant*d^2) := by
    field_simp [hLp.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hm _) (by positivity)


theorem normalized_residual_endpoint_bound {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s) :
    |unnormalizedResidual G d t/(d^2*endpointWeight d)| ≤
      (1/(4*Real.pi))*((5*kernelUyCap)*|1-(t/d)^2|+endpointResidualConstant/(endpointWeight d)) := by
  exact normalize_any_endpoint_bound hd hdπ
    (unnormalized_residual_endpoint_bound hG hd hdπ ht0 ht hY h0 hcap hcone)

theorem endpointWeight_tendsto_atTop : Tendsto endpointWeight (𝓝[>] (0:ℝ)) atTop := by
  have h : Tendsto (fun d : ℝ => Real.pi/d) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos)
  exact tendsto_atTop_add_const_left _ (1:ℝ) (Real.tendsto_log_atTop.comp h)

theorem endpoint_tendsto_zero_from_bound {G f : ℝ → ℝ}
    (hright : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hestimate : ∀ d, 0 < d → 5*d ≤ Real.pi → G d ≤ 2*d →
      |f d| ≤ (1/(4*Real.pi))*((5*kernelUyCap)*|1-(G d/d)^2|+
        endpointResidualConstant/endpointWeight d)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := fun d =>
    (1/(4*Real.pi))*((5*kernelUyCap)*|1-(G d/d)^2| + endpointResidualConstant/(endpointWeight d))
  have hh1 : Tendsto (fun d : ℝ => |1-(G d/d)^2|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hright.pow 2)).abs
  have hh2 : Tendsto (fun d : ℝ => endpointResidualConstant/(endpointWeight d))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp endpointWeight_tendsto_atTop).const_mul endpointResidualConstant
  have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [g,mul_zero,add_zero] using ((hh1.const_mul (5*kernelUyCap)).add hh2).const_mul (1/(4*Real.pi))
  have hsmall : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), d < Real.pi/5 :=
    (continuousAt_id.eventually_lt continuousAt_const (show (0:ℝ) < Real.pi/5 by positivity))
  have hlt := hright.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  have hbound : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), ‖f d‖ ≤ g d := by
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall.filter_mono nhdsWithin_le_nhds] with d hd h2 hdπ
    have hdpos : 0 < d := hd
    have hdsmall : 5*d ≤ Real.pi := by linarith
    rw [Real.norm_eq_abs]
    exact hestimate d hdpos hdsmall (le_of_lt ((div_lt_iff₀ hdpos).mp h2))
  exact squeeze_zero_norm' hbound hlim


theorem residual_tendsto_zero_on_right {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s)
    (hright : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d : ℝ => unnormalizedResidual G d (G d)/(d^2*endpointWeight d))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply endpoint_tendsto_zero_from_bound hright
  intro d hd hdsmall ht
  have hab : d ∈ Ioc (0:ℝ) Real.pi := ⟨hd,by linarith⟩
  exact normalized_residual_endpoint_bound hG hd hdsmall (h0 d hab) ht hY h0 hcap hcone

theorem normalizedResidual_newCenter_corner_limit (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    Tendsto (fun d : ℝ => unnormalizedResidual G d (G d)/(d^2*endpointWeight d))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let xg := weightedBanachEquiv x
  let G := trialProfile (clampedCandidate newCoefficients) xg
  have hx' : ‖xg.1‖ ≤ 1/200000000 := hx
  obtain ⟨hz,hder,hpositive⟩ := clamped_new_center_margin xg hx'
  have hm : Measurable G := ((clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)).measurable
  have hcone (s : ℝ) (hs : s ∈ Ioc (0:ℝ) Real.pi) : G s ≤ 5*s := by
    have hU := newCenter_upper_cone hs.1 hs.2
    have hX := (extendedPerturbation_abs_le xg hs.1.le).trans
      (mul_le_mul_of_nonneg_right hx' hs.1.le)
    change clampedCandidate newCoefficients s+extendedPerturbation xg s ≤ 5*s
    linarith [le_abs_self (extendedPerturbation xg s),hs.1]
  have hlim : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hder
    have he : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext d
      simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
    rw [he] at hder
    apply hder.congr'
    exact Eventually.of_forall (fun d => by
      rw [slope_def_field, hz, sub_zero, sub_zero])
  exact residual_tendsto_zero_on_right hm (Y := 5*Real.pi) (by positivity)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim

end VortexM2
#print axioms VortexM2.far_integral_endpoint_bound

#print axioms VortexM2.normalized_residual_endpoint_bound

#print axioms VortexM2.residual_tendsto_zero_on_right

#print axioms VortexM2.normalizedResidual_newCenter_corner_limit
