import VortexM2.LogAverage
import VortexM2.SourceEndpoint
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem multiplier_near_error {G : ℝ → ℝ} {d t Y : ℝ} (hG : Measurable G)
    (hd : 0<d) (hdπ : 5*d≤Real.pi) (ht0 : 0≤t) (ht : t≤2*d)
    (h0 : ∀ s ∈ Ioc 0 Real.pi, 0≤G s)
    (hcap : ∀ s ∈ Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s ∈ Ioc 0 Real.pi, G s≤5*s) :
    |∫ s in (0:ℝ)..(4*d), Real.exp (-(G s))*kernelW d t s (G s)| ≤
      d*(∫ x in (0:ℝ)..4, nearWEnvelope x) := by
  have h4 : 4*d≤Real.pi := by linarith
  let J := fun s => Real.exp (-(G s))*kernelW d t s (G s)
  let E := fun s => nearWEnvelope (s/d)
  have hi : IntervalIntegrable J volume 0 Real.pi :=
    weightedBoundary_intervalIntegrable hG ⟨hd.le,by linarith⟩ ht0 h0 hcap
  have hd0 : 0≤4*d := by positivity
  have hi' : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd0]
    exact hi.1.mono_set (Ioc_subset_Ioc_right h4)
  have he : IntervalIntegrable E volume 0 (4*d) := by
    have h := nearWEnvelope_integrable.comp_mul_left d⁻¹
    simpa only [E,div_eq_mul_inv,inv_inv,zero_mul,mul_zero,mul_comm] using h
  calc
    |∫ s in (0:ℝ)..(4*d), J s| ≤ (∫ s in (0:ℝ)..(4*d), |J s|) :=
      intervalIntegral.abs_integral_le_integral_abs hd0
    _ ≤ ∫ s in (0:ℝ)..(4*d), E s := by
      simp_rw [intervalIntegral.integral_of_le hd0]
      apply integral_mono_ae hi'.abs.1 he.1
      let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (4*d))
      have hx := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) (4*d)) measurableSet_Ioc
      have hn : ∀ᵐ s ∂μ, s ≠ d := ae_restrict_of_ae (by
        rw [ae_iff]
        simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton d)
      filter_upwards [hx,hn] with s hs hsd
      have hs' : s∈Ioc 0 Real.pi := ⟨hs.1,hs.2.trans h4⟩
      have hy := h0 s hs'
      have hh := near_kernelW_uniform hd hdπ ht0 ht hs.1 hs.2 hsd hy (hcone s hs')
      have hexp : Real.exp (-(G s)) ≤ 1 := by
        rw [←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [J,E]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans hh
    _ = _ := nearWEnvelope_scale hd

noncomputable def multiplierFarCap : ℝ := 5*kernelUyCap+farTaylorConstant/4

theorem multiplier_far_error_point {s d t y : ℝ} (hs : 0<s) (hsπ : s≤Real.pi)
    (hd : 0≤d) (hfar : 4*d≤s) (ht0 : 0≤t) (ht : t≤2*d)
    (hy0 : 0≤y) (hy : y≤5*s) :
    |Real.exp (-y)*(kernelW d t s y-2*t*kernelU s y)| ≤ multiplierFarCap*(d^2/s^2) := by
  have hR := far_centered_remainder_uniform hs hsπ hd hfar ht0 ht hy0 hy
  have hRy : |kernelW d t s y-2*t*kernelU s y-(d^2-t^2)*kernelUy s y|
      ≤ farTaylorConstant*(d^3/s^3) := by
    convert hR using 2
    unfold kernelCorrected
    ring
  have hU := kernelUy_cone_upper hs hsπ hy0 hy
  have hA : |d^2-t^2|≤5*d^2 := by
    have hsq := pow_le_pow_left₀ ht0 ht 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg d,sq_nonneg t]
  have hD : d/s ≤ 1/4 := (div_le_iff₀ hs).mpr (by linarith)
  have hQ : d^3/s^3 ≤ (1/4)*(d^2/s^2) := by
    rw [show d^3/s^3=(d/s)*(d^2/s^2) by ring]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have he : Real.exp (-y)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  let P := kernelW d t s y-2*t*kernelU s y
  let A := (d^2-t^2)*kernelUy s y
  change |P| ≤ _
  have htriangle : |P| ≤ |P-A|+|A| := by simpa only [sub_add_cancel] using abs_add_le (P-A) A
  have hcap : 0≤farTaylorConstant := by unfold farTaylorConstant; positivity
  have hAr : |A| ≤ (5*d^2)*(kernelUyCap/s^2) := by
    dsimp only [A]
    rw [abs_mul]
    exact mul_le_mul hA hU (abs_nonneg _) (by positivity)
  calc
    _ ≤ |P-A|+|A| := htriangle
    _ ≤ farTaylorConstant*(d^3/s^3)+(5*d^2)*(kernelUyCap/s^2) := add_le_add hRy hAr
    _ ≤ farTaylorConstant*((1/4)*(d^2/s^2))+(5*d^2)*(kernelUyCap/s^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hQ hcap) _
    _ = _ := by unfold multiplierFarCap; ring

theorem multiplier_far_error_integral {G : ℝ → ℝ} {d t : ℝ}
    (hd : 0<d) (hfar : 4*d≤Real.pi) (ht0 : 0≤t) (ht : t≤2*d)
    (h0 : ∀ s ∈ Ioc 0 Real.pi, 0≤G s)
    (hcone : ∀ s ∈ Ioc 0 Real.pi, G s≤5*s)
    (hi : IntervalIntegrable
      (fun s => Real.exp (-(G s))*(kernelW d t s (G s)-2*t*kernelU s (G s)))
      volume (4*d) Real.pi) :
    |∫ s in (4*d)..Real.pi, Real.exp (-(G s))*(kernelW d t s (G s)-2*t*kernelU s (G s))| ≤
       multiplierFarCap*d/4 := by
  have h4 : 0<4*d := by positivity
  have hC : 0 ≤ multiplierFarCap := by unfold multiplierFarCap kernelUyCap farTaylorConstant; positivity
  have hNZ : (0:ℝ) ∉ uIcc (4*d) Real.pi := by rw [uIcc_of_le hfar]; exact fun h => h4.not_le h.1
  have hct : ContinuousOn (fun s : ℝ => (s^2)⁻¹) (Icc (4*d) Real.pi) :=
    (continuousOn_id.pow 2).inv₀ (fun s hs => pow_ne_zero _ (h4.trans_le hs.1).ne')
  have hI : IntervalIntegrable (fun s : ℝ => (multiplierFarCap*d^2)*(s^2)⁻¹) volume (4*d) Real.pi :=
    (uIcc_of_le hfar ▸ continuousOn_const.mul hct :
      ContinuousOn (fun s : ℝ => (multiplierFarCap*d^2)*(s^2)⁻¹) (uIcc (4*d) Real.pi)).intervalIntegrable
  have hint := intervalIntegral.abs_integral_le_integral_abs (μ:=volume)
    (f:=fun s => Real.exp (-(G s))*(kernelW d t s (G s)-2*t*kernelU s (G s))) hfar
  refine hint.trans ((intervalIntegral.integral_mono_on hfar hi.abs hI (fun s hs => ?_)).trans ?_)
  · have hs' : s∈Ioc 0 Real.pi := ⟨h4.trans_le hs.1,hs.2⟩
    simpa [div_eq_mul_inv, mul_assoc] using
      multiplier_far_error_point hs'.1 hs'.2 hd.le hs.1 ht0 ht (h0 s hs') (hcone s hs')
  · rw [intervalIntegral.integral_const_mul]
    have hInv : (∫ s in (4*d)..Real.pi, (s^2)⁻¹)=(4*d)⁻¹-Real.pi⁻¹ := by
      have hh := @integral_zpow (4*d) Real.pi (-2) (Or.inr ⟨by norm_num,hNZ⟩)
      convert hh using 1
      norm_num [zpow_neg,sub_eq_add_neg,add_comm]
      ring
    rw [hInv]
    have hle : (4*d)⁻¹-Real.pi⁻¹≤(4*d)⁻¹ := sub_le_self _ (by positivity)
    calc
      _ ≤ (multiplierFarCap*d^2)*(4*d)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by field_simp [hd.ne']; ring

noncomputable def multiplierErrorCap : ℝ :=
  (∫ x in (0:ℝ)..4, nearWEnvelope x)+multiplierFarCap/4

theorem multiplier_remainder {G : ℝ → ℝ} {d t Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (hd : 0<d) (hdπ : 5*d≤Real.pi) (ht0 : 0≤t) (ht : t≤2*d)
    (h0 : ∀ s ∈ Ioc 0 Real.pi, 0≤G s)
    (hcap : ∀ s ∈ Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s ∈ Ioc 0 Real.pi, G s≤5*s) :
    |(∫ s in (0:ℝ)..Real.pi, Real.exp (-(G s))*kernelW d t s (G s))-
      2*t*(∫ s in (4*d)..Real.pi, Real.exp (-(G s))*kernelU s (G s))| ≤ d*multiplierErrorCap := by
  have h4 : 4*d≤Real.pi := by linarith
  have h4p : 0<4*d := by positivity
  let J := fun s => Real.exp (-(G s))*kernelW d t s (G s)
  let U := fun s => Real.exp (-(G s))*kernelU s (G s)
  have hi : IntervalIntegrable J volume 0 Real.pi :=
    weightedBoundary_intervalIntegrable hG ⟨hd.le,by linarith⟩ ht0 h0 hcap
  have hi1 : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4p.le]
    exact hi.1.mono_set (Ioc_subset_Ioc_right h4)
  have hi2 : IntervalIntegrable J volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hi.1.mono_set (Ioc_subset_Ioc_left h4p.le)
  have hu : IntervalIntegrable U volume (4*d) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h4]
    exact (weighted_kernelU_continuousOn hc).mono (fun s hs => ⟨h4p.trans_le hs.1,hs.2⟩)
  have heq : (fun s => Real.exp (-(G s))*(kernelW d t s (G s)-2*t*kernelU s (G s))) =
      (fun s => J s - (2*t)*U s) := by
    funext s
    dsimp only [J,U]
    ring
  have he : IntervalIntegrable
      (fun s => Real.exp (-(G s))*(kernelW d t s (G s)-2*t*kernelU s (G s))) volume (4*d) Real.pi := by
    rw [heq]
    exact hi2.sub (hu.const_mul _)
  have hn := multiplier_near_error hG hd hdπ ht0 ht h0 hcap hcone
  have hf := multiplier_far_error_integral hd h4 ht0 ht h0 hcone he
  rw [heq,intervalIntegral.integral_sub hi2 (hu.const_mul _),intervalIntegral.integral_const_mul] at hf
  change |(∫ s in (0:ℝ)..Real.pi, J s)-2*t*(∫ s in (4*d)..Real.pi, U s)| ≤ _
  rw [←intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_assoc]
  exact ((abs_add_le _ _).trans (add_le_add hn hf)).trans_eq (by unfold multiplierErrorCap; ring)

theorem boundaryMultiplier_corner_limit {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s ∈ Ioc 0 Real.pi, 0≤G s)
    (hcap : ∀ s ∈ Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s ∈ Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d => boundaryMultiplier G d (G d)/(d*endpointWeight d))
      (𝓝[>] (0:ℝ)) (𝓝 (1/(2*Real.pi))) := by
  let I := fun d => ∫ s in (4*d)..Real.pi, Real.exp (-(G s))*kernelU s (G s)
  let J := fun d => ∫ s in (0:ℝ)..Real.pi, Real.exp (-(G s))*kernelW d (G d) s (G s)
  let E := fun d => (J d-2*G d*I d)/(d*endpointWeight d)
  have hIs : Tendsto (fun d => I d/endpointWeight d) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    kernelU_log_average h hc
  have hsmall : ∀ᶠ d in 𝓝[>] (0:ℝ), d < Real.pi/5 :=
    (eventually_lt_nhds (show (0:ℝ)<Real.pi/5 by positivity)).filter_mono nhdsWithin_le_nhds
  have hlt := h.eventually_lt_const (show (1:ℝ)<2 by norm_num)
  have hE : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (show ∀ᶠ d in 𝓝[>] (0:ℝ), ‖E d‖ ≤ multiplierErrorCap/endpointWeight d from ?_) ?_
    · filter_upwards [self_mem_nhdsWithin,hsmall,hlt] with d hd hdπ h2
      have hp : 0<d := hd
      have hs : 5*d≤Real.pi := by linarith
      have hh : d∈Ioc 0 Real.pi := ⟨hp,by linarith⟩
      have hL := endpointWeight_ge_one (⟨d,hp.le,hh.2⟩ : PhaseInterval) hp
      have hpL : 0<endpointWeight d := by linarith
      have hest := multiplier_remainder hG hc hp hs (h0 d hh) ((div_lt_iff₀ hp).mp h2).le h0 hcap hcone
      rw [Real.norm_eq_abs]
      change |(J d-2*G d*I d)/(d*endpointWeight d)| ≤ _
      rw [abs_div,abs_of_pos (mul_pos hp hpL)]
      apply (div_le_iff₀ (mul_pos hp hpL)).mpr
      refine hest.trans_eq ?_
      field_simp [hpL.ne']
      ring
    · simpa only [div_eq_mul_inv,mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp endpointWeight_tendsto_atTop).const_mul multiplierErrorCap
  have htotal := (hE.add ((h.mul hIs).const_mul 2)).const_mul (1/(4*Real.pi))
  simp only [one_mul,mul_one,zero_add] at htotal
  rw [show (1/(4*Real.pi))*2=1/(2*Real.pi) by ring] at htotal
  refine htotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hsmall] with d hd hdπ
  have hp : 0<d := hd
  have hL := endpointWeight_ge_one (⟨d,hp.le,by linarith⟩ : PhaseInterval) hp
  have hl : endpointWeight d ≠ 0 := by linarith
  change (1/(4*Real.pi))*(E d+2*(G d/d*(I d/endpointWeight d))) =
    ((1/(4*Real.pi))*J d)/(d*endpointWeight d)
  dsimp only [E]
  field_simp [hp.ne',hl,Real.pi_ne_zero]
  ring

theorem newCenter_boundaryMultiplier_corner_limit (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    Tendsto (fun d : ℝ => boundaryMultiplier G d (G d)/(d*endpointWeight d)) (𝓝[>] (0:ℝ)) (𝓝 (1/(2*Real.pi))) := by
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
  have hc : Continuous G := (clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)
  exact boundaryMultiplier_corner_limit hm hc.continuousOn (Y := 5*Real.pi)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim

#print axioms multiplier_near_error
#print axioms multiplier_far_error_point
#print axioms multiplier_far_error_integral
#print axioms multiplier_remainder
#print axioms boundaryMultiplier_corner_limit
#print axioms newCenter_boundaryMultiplier_corner_limit
end VortexM2
