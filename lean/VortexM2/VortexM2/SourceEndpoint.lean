import VortexM2.EndpointResidual

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

noncomputable def sourceRowMassDensity (G : ℝ → ℝ) (d t s : ℝ) : ℝ :=
    |(5*s)*(Real.exp (-(G s))*kernelCorrected d t s (G s))|

theorem near_source_mass_point {d s y t : ℝ}
    (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hs : 0 < s) (hnear : s ≤ 4*d) (hmiss : s ≠ d) (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |(5*s)*(Real.exp (-y)*kernelCorrected d t s y)| ≤
      20*d*nearWEnvelope (s/d)+4*d*nearAngularCap := by
  have hW := near_kernelW_uniform hd hdπ ht0 ht hs hnear hmiss hy0 hy
  have hsπ : s ≤ Real.pi := by linarith
  have hU := angular_integrand_conic_majorant hs hsπ hy0 hy
  have hPosN : 0 < kernelN s y :=
    (show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by simpa [abs_of_pos hs] using hsπ))
  have hU0 : 0 ≤ kernelU s y := by
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy0) hPosN.le)
  have he : Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcor := correctionH_le_height t
  have hc0 := correctionH_nonneg_of_nonneg ht0
  have hU5 : (5*s)*(Real.exp (-y)*kernelU s y) ≤ nearAngularCap := by
    have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ 5*s by positivity)
    have he : (5*s)*(1+Real.pi^2*5/(2*s)) = 5*s+Real.pi^2*5^2/2 := by
      field_simp [hs.ne']
      ring
    rw [he] at h
    unfold nearAngularCap
    linarith
  have hKb := abs_sub (kernelW d t s y) (2*correctionH t*kernelU s y)
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ 5*s by positivity), abs_of_nonneg hU0, abs_of_nonneg hc0,
    abs_of_nonneg (show (0:ℝ)≤2 by norm_num), abs_of_pos (Real.exp_pos _)] at hKb ⊢
  unfold kernelCorrected
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKb (Real.exp_pos _).le)
    (show 0 ≤ 5*s by positivity)).trans
  rw [mul_add, mul_add]
  have hW' := (mul_le_of_le_one_left (abs_nonneg _) he).trans hW
  have hww := (mul_le_mul_of_nonneg_left hW' (show 0 ≤ 5*s by positivity)).trans
    (mul_le_mul_of_nonneg_right (show 5*s ≤ 20*d by linarith) (nearWEnvelope_nonneg _))
  have hU' : (5*s)*(Real.exp (-y)*(2*correctionH t*kernelU s y)) ≤ 4*d*nearAngularCap := by
    rw [show (5*s)*(Real.exp (-y)*(2*correctionH t*kernelU s y)) =
          (2*correctionH t)*((5*s)*(Real.exp (-y)*kernelU s y)) by ring]
    exact mul_le_mul (show 2*correctionH t ≤ 4*d by linarith) hU5
      (mul_nonneg (mul_nonneg (by norm_num) hs.le) (mul_nonneg (Real.exp_pos _).le hU0)) (by positivity)
  exact add_le_add hww hU'

theorem source_mass_integral_endpoint {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s) :
    (∫ s in (0:ℝ)..Real.pi, sourceRowMassDensity G d t s) ≤
      (5*kernelUyCap)*|d^2-t^2| * Real.log (Real.pi/(4*d))+endpointResidualConstant*d^2 := by
  have h4 : 4*d ≤ Real.pi := by linarith
  have ht4 : 0 ≤ 4*d := by positivity
  have hint : IntervalIntegrable (sourceRowMassDensity G d t) volume 0 Real.pi := by
    apply IntervalIntegrable.abs
    apply source_tangent_intervalIntegrable hG (H := fun s : ℝ => 5*s)
      (measurable_const.mul measurable_id) (d := d) (t := t) (Y := Y) (κ := 5) (L := 5)
      ⟨hd.le,by linarith⟩ ht0 (by norm_num) h0 hcap hcone
    intro s hs
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5) hs.1.le)]
  have hnear : IntervalIntegrable (sourceRowMassDensity G d t) volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht4]
    exact hint.1.mono_set (Ioc_subset_Ioc_right h4)
  have hfar : IntervalIntegrable (sourceRowMassDensity G d t) volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hint.1.mono_set (Ioc_subset_Ioc_left ht4)
  have n := near_integral_from_envelope hd hnear (fun s hs hsd => by
    have hs' : s ∈ Ioc (0:ℝ) Real.pi := ⟨hs.1,hs.2.trans h4⟩
    simpa only [sourceRowMassDensity, abs_abs] using
      near_source_mass_point hd hdπ ht0 ht hs.1 hs.2 hsd (h0 s hs') (hcone s hs'))
  have f := far_integral_from_envelope hd h4 hfar (t := t) (fun s hs => by
    have hs' : s ∈ Ioc (0:ℝ) Real.pi := ⟨by linarith [hs.1], hs.2⟩
    have hh := mul_le_mul_of_nonneg_left
      (far_weighted_kernel_bound hs'.1 hs'.2 hd.le hs.1.le ht0 ht (h0 s hs') (hcone s hs'))
      (show 0 ≤ 5*s from mul_nonneg (by norm_num) hs'.1.le)
    simpa only [sourceRowMassDensity, abs_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤5),
      abs_of_nonneg hs'.1.le] using hh)
  rw [← intervalIntegral.integral_add_adjacent_intervals hnear hfar]
  refine (add_le_add ((le_abs_self _).trans n) ((le_abs_self _).trans f)).trans_eq ?_
  unfold endpointResidualConstant
  ring

noncomputable def normalizedSourceMass (G : ℝ → ℝ) (d t : ℝ) : ℝ :=
  ((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, sourceRowMassDensity G d t s))/
    (d^2*endpointWeight d)

theorem normalizedSourceMass_corner_limit {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s)
    (hright : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d : ℝ => normalizedSourceMass G d (G d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply endpoint_tendsto_zero_from_bound hright
  intro d hd hdπ ht
  have hs : d ∈ Ioc (0:ℝ) Real.pi := ⟨hd,by linarith⟩
  have hm := source_mass_integral_endpoint hG hd hdπ (h0 d hs) ht h0 hcap hcone
  have hn : 0 ≤ (∫ s in (0:ℝ)..Real.pi, sourceRowMassDensity G d (G d) s) :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun s _ => abs_nonneg _)
  apply normalize_any_endpoint_bound hd hdπ
  rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem newCenter_sourceMass_corner_limit (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    Tendsto (fun d : ℝ => normalizedSourceMass G d (G d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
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
    exact Eventually.of_forall (fun d => by rw [slope_def_field,hz,sub_zero,sub_zero])
  exact normalizedSourceMass_corner_limit hm (Y := 5*Real.pi)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim

end VortexM2
#print axioms VortexM2.source_mass_integral_endpoint

#print axioms VortexM2.newCenter_sourceMass_corner_limit
