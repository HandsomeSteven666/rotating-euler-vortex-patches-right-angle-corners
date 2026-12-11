import VortexM2.MultiplierProfileModulus
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def uniformKernelShift (Y η : ℝ) : ℝ :=
  2*(η*Real.pi)*Real.pi+4*logKernelL1Modulus (2*(η*Real.pi))+(η*Real.pi)*uniformWEnvelope Y

theorem uniformKernelShift_tendsto_zero (Y : ℝ) :
    Tendsto (uniformKernelShift Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hδ := h0.mul_const Real.pi
  simp only [zero_mul] at hδ
  have h2 : Tendsto (fun η : ℝ => 2*(η*Real.pi)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hδ.const_mul 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact mul_pos (by norm_num) (mul_pos (show 0<η from hη) Real.pi_pos)
  simpa only [uniformKernelShift,Function.comp_apply,mul_zero,zero_mul,add_zero] using
    ((((hδ.const_mul 2).mul_const Real.pi).add ((logKernelL1Modulus_zero.comp h2).const_mul 4)).add
      (hδ.mul_const (uniformWEnvelope Y)))

theorem abs_div_le_uniform {x B K a den : ℝ} (ha : 0<a) (hd : a≤den)
    (h : |x|≤K*B) : |x/den|≤K*(B/a) := by
  have hdp := ha.trans_le hd
  rw [abs_div,abs_of_pos hdp]
  have hp : 0≤K*B := (abs_nonneg x).trans h
  exact ((div_le_div_of_nonneg_right h hdp.le).trans (div_le_div_of_nonneg_left hp ha hd)).trans_eq
    (by ring)

noncomputable def coneResidualProfileCap (Y : ℝ) : ℝ :=
  Real.pi*uniformWEnvelope Y+Real.pi*(2*(Real.pi+5*Real.pi^2/2))

noncomputable def cornerDiagonalUniformModulus (Y η : ℝ) : ℝ :=
  η*coneResidualProfileCap Y+Y*uniformKernelShift Y η+
    (2*(η*Real.pi))*(∫ p : ℝ × ℝ, |Real.exp (-p.2)*kernelU p.1 p.2| ∂(phaseMeasure.prod (heightMeasure Y)))

noncomputable def normalizedSourceUniformModulus (Y η : ℝ) : ℝ :=
  2*uniformKernelShift Y η+2*coneWeightedUCap*η+2*(η*Real.pi)*(Real.pi+5*Real.pi^2/2)

theorem cornerDiagonalUniformModulus_tendsto_zero (Y : ℝ) :
    Tendsto (cornerDiagonalUniformModulus Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [cornerDiagonalUniformModulus,mul_zero,zero_mul,add_zero] using
    (((h0.mul_const (coneResidualProfileCap Y)).add ((uniformKernelShift_tendsto_zero Y).const_mul Y)).add
      (((h0.mul_const Real.pi).const_mul 2).mul_const
        (∫ p : ℝ × ℝ, |Real.exp (-p.2)*kernelU p.1 p.2| ∂(phaseMeasure.prod (heightMeasure Y)))))

theorem normalizedSourceUniformModulus_tendsto_zero (Y : ℝ) :
    Tendsto (normalizedSourceUniformModulus Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [normalizedSourceUniformModulus,mul_zero,zero_mul,add_zero] using
    ((((uniformKernelShift_tendsto_zero Y).const_mul 2).add (h0.const_mul (2*coneWeightedUCap))).add
      (((h0.mul_const Real.pi).const_mul 2).mul_const (Real.pi+5*Real.pi^2/2)))

theorem positive_profile_difference_multiplier {G H : ℝ → ℝ} {a d η Y : ℝ}
    (hG : Measurable G) (hH : Measurable H) (ha : 0<a) (had : a≤d) (hdπ : d≤Real.pi) (hη : 0<η)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (h1 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hrel : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s) :
    |boundaryMultiplier H d (H d)/(d*endpointWeight d)-
      boundaryMultiplier G d (G d)/(d*endpointWeight d)| ≤
      (1/(4*Real.pi))*(uniformKernelShift Y η/a) := by
  have hd := ha.trans_le had
  have hh : d∈Ioc 0 Real.pi := ⟨hd,hdπ⟩
  have hi : d∈Icc 0 Real.pi := ⟨hd.le,hdπ⟩
  let δ := η*Real.pi
  have hδ : 0<δ := mul_pos hη Real.pi_pos
  have hδ' (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |H s-G s|≤δ :=
    (hrel s hs).trans (mul_le_mul_of_nonneg_left hs.2 hη.le)
  have hW := boundaryMultiplier_shift_bound hG hH hi hi (h0 d hh) (h1 d hh) hδ
    (by simpa using hδ.le) (hδ' d hh) h0 h1 hGY hHY hδ'
  have hE := kernelWEnvelope_integral_uniform hi (h0 d hh) (hGY d hh)
  have hL := endpointWeight_ge_one (⟨d,hi⟩ : PhaseInterval) hd
  have hdL : a≤d*endpointWeight d := had.trans (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hL)])
  rw [←sub_div]
  apply abs_div_le_uniform ha hdL
  refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤1/(4*Real.pi)))
  exact add_le_add_left (mul_le_mul_of_nonneg_left hE hδ.le) _

theorem positive_profile_difference_source {G H K : ℝ → ℝ} {a d Y L η : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hK : Measurable K)
    (ha : 0<a) (had : a≤d) (hdπ : d≤Real.pi) (hL : 0≤L) (hη : 0<η)
    (hG0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hH0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGc : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hHc : ∀ s∈Ioc 0 Real.pi, H s≤5*s)
    (hrel : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s)
    (hdir : ∀ s∈Ioc 0 Real.pi, |K s|≤L*s) :
    |sourceDerivativeRow H K d (H d)-sourceDerivativeRow G K d (G d)| ≤
      L*(normalizedSourceUniformModulus Y η/(4*a^2)) := by
  have hd := ha.trans_le had
  have hh : d∈Ioc 0 Real.pi := ⟨hd,hdπ⟩
  have hi : d∈Icc 0 Real.pi := ⟨hd.le,hdπ⟩
  let δ := η*Real.pi
  let B := uniformKernelShift Y η
  let C := Real.pi+Real.pi^2*5/2
  have hδ : 0<δ := mul_pos hη Real.pi_pos
  have hδ' : |H d-G d|≤δ := (hrel d hh).trans (mul_le_mul_of_nonneg_left hdπ hη.le)
  have hE (t : ℝ) (ht : 0≤t) (htY : t≤Y) :
      2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s) ≤ B :=
    add_le_add_left (mul_le_mul_of_nonneg_left (kernelWEnvelope_integral_uniform hi ht htY) hδ.le) _
  have hCu : |correctionH (H d)|≤1 := by
    rw [abs_of_nonneg (correctionH_nonneg_of_nonneg (hH0 d hh))]
    unfold correctionH
    linarith [Real.exp_pos (-(H d))]
  have hP := source_row_profile_difference_bound hG hH hK hi (hH0 d hh) hL hη
    hG0 hH0 hGY hHY hGc hHc hrel hdir
  have hS := source_row_difference_bound hG hK hi hi (hG0 d hh) (hH0 d hh) hL hδ
    (by simp [hδ.le]) hδ' hG0 hGY hGc hdir
  have hp : 0≤2*coneWeightedUCap*η := by unfold coneWeightedUCap kernelUyCap; positivity
  have hPc : 2*|correctionH (H d)| *coneWeightedUCap*η≤2*coneWeightedUCap*η := by
    have hm := mul_le_mul_of_nonneg_right hCu hp
    linarith
  have hPP := hP.trans (mul_le_mul_of_nonneg_left (add_le_add (hE (H d) (hH0 d hh) (hHY d hh)) hPc)
    (mul_nonneg hL Real.pi_pos.le))
  have hSS := hS.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hE (G d) (hG0 d hh) (hGY d hh)) (2*δ*C))
    (mul_nonneg hL Real.pi_pos.le))
  have hraw : |unnormalizedSourceRow H K d (H d)-unnormalizedSourceRow G K d (G d)|≤
      (L*Real.pi)*normalizedSourceUniformModulus Y η := by
    have h := (abs_add_le (unnormalizedSourceRow H K d (H d)-unnormalizedSourceRow G K d (H d))
      (unnormalizedSourceRow G K d (H d)-unnormalizedSourceRow G K d (G d))).trans (add_le_add hPP hSS)
    rw [sub_add_sub_cancel] at h
    exact h.trans_eq (by dsimp only [B,C,δ,normalizedSourceUniformModulus]; ring)
  have hLw := endpointWeight_ge_one (⟨d,hi⟩ : PhaseInterval) hd
  have hdp : 4*Real.pi*a^2≤4*Real.pi*d^2*endpointWeight d := by
    have hp := pow_le_pow_left₀ ha.le had 2
    have hp' := mul_le_mul_of_nonneg_left hp (show 0≤4*Real.pi by positivity)
    exact hp'.trans (le_mul_of_one_le_right (by positivity) hLw)
  have hapos : 0<4*Real.pi*a^2 := by positivity
  unfold sourceDerivativeRow
  change |(1/(4*Real.pi*d^2*endpointWeight d))*unnormalizedSourceRow H K d (H d)-
      (1/(4*Real.pi*d^2*endpointWeight d))*unnormalizedSourceRow G K d (G d)|≤_
  rw [←mul_sub]
  rw [show ∀ z : ℝ, (1/(4*Real.pi*d^2*endpointWeight d))*z=z/(4*Real.pi*d^2*endpointWeight d) from fun z => by ring]
  exact (abs_div_le_uniform hapos hdp hraw).trans_eq (by field_simp [ha.ne',Real.pi_ne_zero]; ring)

theorem positive_profile_difference_residual {G H : ℝ → ℝ} {a d Y η : ℝ}
    (hG : Measurable G) (hH : Measurable H) (ha : 0<a) (had : a≤d) (hdπ : d≤Real.pi) (hη : 0<η)
    (hG0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hH0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGc : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hHc : ∀ s∈Ioc 0 Real.pi, H s≤5*s)
    (hrel : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s) :
    |d*(continuousResidual H d-continuousResidual G d)|≤
      (1/(4*Real.pi))*(cornerDiagonalUniformModulus Y η/a) := by
  have hd := ha.trans_le had
  have hh : d∈Ioc 0 Real.pi := ⟨hd,hdπ⟩
  have hi : d∈Icc 0 Real.pi := ⟨hd.le,hdπ⟩
  have hY : 0≤Y := (hG0 d hh).trans (hGY d hh)
  let δ := η*Real.pi
  have hδ : 0<δ := mul_pos hη Real.pi_pos
  have hδ' : |H d-G d|≤δ := (hrel d hh).trans (mul_le_mul_of_nonneg_left hdπ hη.le)
  have hE := kernelWEnvelope_integral_uniform hi (hG0 d hh) (hGY d hh)
  have hcor : correctionH (H d)≤1 := by unfold correctionH; linarith [Real.exp_pos (-(H d))]
  have hP := residual_profile_bound hG hH hi (hH0 d hh) (hHY d hh) hG0 hH0 hGY hHY hGc hHc hη.le hrel
  have hS := residual_shift_bound hG hi hi (hG0 d hh) (hH0 d hh) hY hG0 hGY hδ (by simp [hδ.le]) hδ'
  have hP' : |unnormalizedResidual H d (H d)-unnormalizedResidual G d (H d)|≤
      (1/(4*Real.pi))*η*coneResidualProfileCap Y := by
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤(1/(4*Real.pi))*η))
    unfold coneResidualProfileCap
    have hc : 2*correctionH (H d)*(Real.pi+5*Real.pi^2/2) ≤ 2*(Real.pi+5*Real.pi^2/2) := by
      have hh := mul_le_mul_of_nonneg_right hcor (show 0≤2*(Real.pi+5*Real.pi^2/2) by positivity)
      linarith
    exact add_le_add_left (mul_le_mul_of_nonneg_left hc Real.pi_pos.le) _

  have hS' := hS.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hE hδ.le) _) hY) _)
    (show 0≤1/(4*Real.pi) by positivity))
  have hraw : |unnormalizedResidual H d (H d)-unnormalizedResidual G d (G d)|≤
      (1/(4*Real.pi))*cornerDiagonalUniformModulus Y η := by
    have h := (abs_add_le (unnormalizedResidual H d (H d)-unnormalizedResidual G d (H d))
      (unnormalizedResidual G d (H d)-unnormalizedResidual G d (G d))).trans (add_le_add hP' hS')
    rw [sub_add_sub_cancel] at h
    exact h.trans_eq (by dsimp only [δ,cornerDiagonalUniformModulus,uniformKernelShift]; ring)
  have hLw := endpointWeight_ge_one (⟨d,hi⟩ : PhaseInterval) hd
  have hL : 0<endpointWeight d := by linarith
  have hden : a≤d*endpointWeight d := had.trans (le_mul_of_one_le_right hd.le hLw)
  rw [continuousResidual,continuousResidual,if_neg hd.ne',if_neg hd.ne']
  rw [show d*(unnormalizedResidual H d (H d)/(d^2*endpointWeight d)-
      unnormalizedResidual G d (G d)/(d^2*endpointWeight d))=
      (unnormalizedResidual H d (H d)-unnormalizedResidual G d (G d))/(d*endpointWeight d) by
      field_simp [hd.ne',hL.ne']; ring]
  exact abs_div_le_uniform ha hden hraw

#print axioms uniformKernelShift_tendsto_zero
#print axioms cornerDiagonalUniformModulus_tendsto_zero
#print axioms normalizedSourceUniformModulus_tendsto_zero
#print axioms positive_profile_difference_multiplier
#print axioms positive_profile_difference_source
#print axioms positive_profile_difference_residual
end VortexM2
