import VortexM2.BoundaryContinuity
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem weighted_source_U_integrable {G H : ℝ → ℝ} {L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s)
    (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    IntervalIntegrable (fun s => H s* (Real.exp (-G s)*kernelU s (G s))) volume 0 Real.pi := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let F := fun s => H s*(Real.exp (-G s)*kernelU s (G s))
  let B := L*(Real.pi+Real.pi^2*κ/2)
  have hm : Measurable F := by
    dsimp only [F,kernelU,kernelN]
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hB : Integrable (fun _ : ℝ => B) μ := integrable_const B
  refine hB.mono' hm.aestronglyMeasurable ?_
  have hAe := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  filter_upwards [hAe] with s hs
  have hU := angular_integrand_conic_majorant hs.1 hs.2 (h0 s hs) (hcone s hs)
  have hN : 0 < kernelN s (G s) := (show 0<2/Real.pi^2*s^2 by have := hs.1; positivity).trans_le
    (kernelN_angular_minorant (y:=G s) (by simpa [abs_of_pos hs.1] using hs.2))
  have hUp : 0≤kernelU s (G s) := by
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr (h0 s hs)) hN.le)
  rw [Real.norm_eq_abs]
  dsimp only [F,B]
  rw [abs_mul,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hUp)]
  refine (mul_le_mul (hh s hs) hU (mul_nonneg (Real.exp_pos _).le hUp) (by have := hs.1; positivity)).trans ?_
  rw [show (L*s)*(1+Real.pi^2*κ/(2*s))=L*(s+Real.pi^2*κ/2) by field_simp [hs.1.ne']; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hs.2 _) hL

theorem weighted_source_U_L1_bound {G H : ℝ → ℝ} {L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s)
    (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    |∫ s in (0:ℝ)..Real.pi, H s*(Real.exp (-G s)*kernelU s (G s))| ≤
      L*Real.pi*(Real.pi+Real.pi^2*κ/2) := by
  let F := fun s => H s*(Real.exp (-G s)*kernelU s (G s))
  let B := L*(Real.pi+Real.pi^2*κ/2)
  have hi : IntervalIntegrable F volume 0 Real.pi := weighted_source_U_integrable hG hH hL h0 hcone hh
  have h₁ : (∫ s in (0:ℝ)..Real.pi, |F s|) ≤ ∫ _ in (0:ℝ)..Real.pi, B := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_mono_ae hi.abs.1 (integrable_const B)
    have hAe := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
    filter_upwards [hAe] with s hs
    have hU := angular_integrand_conic_majorant hs.1 hs.2 (h0 s hs) (hcone s hs)
    have hN : 0 < kernelN s (G s) := (show 0<2/Real.pi^2*s^2 by have := hs.1; positivity).trans_le
      (kernelN_angular_minorant (y:=G s) (by simpa [abs_of_pos hs.1] using hs.2))
    have hUp : 0≤kernelU s (G s) :=
      add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr (h0 s hs)) hN.le)
    dsimp only [F,B]
    rw [abs_mul,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hUp)]
    refine (mul_le_mul (hh s hs) hU (mul_nonneg (Real.exp_pos _).le hUp)
      (by have := hs.1; positivity)).trans ?_
    rw [show (L*s)*(1+Real.pi^2*κ/(2*s))=L*(s+Real.pi^2*κ/2) by field_simp [hs.1.ne']; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hs.2 _) hL
  refine ((intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans h₁).trans_eq ?_
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  dsimp only [B]
  ring

theorem weighted_source_W_integrable {G H : ℝ → ℝ} {d t Y L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (ht : 0≤t) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    IntervalIntegrable (fun s => H s*(Real.exp (-G s)*kernelW d t s (G s))) volume 0 Real.pi := by
  have hK := source_tangent_intervalIntegrable hG hH hd ht hL h0 hY hcone hh
  have hU := weighted_source_U_integrable hG hH hL h0 hcone hh
  convert hK.add (hU.const_mul (2*correctionH t)) using 1
  funext s
  dsimp only [kernelCorrected]
  ring

noncomputable def unnormalizedSourceRow (G H : ℝ → ℝ) (d t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..Real.pi, H s*(Real.exp (-(G s))*kernelCorrected d t s (G s))

theorem source_row_difference_bound {G H : ℝ → ℝ} {d e t u δ Y L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (he : e∈Icc 0 Real.pi)
    (ht : 0≤t) (hu : 0≤u) (hL : 0≤L) (hδ : 0<δ) (hde : |e-d|≤δ) (htu : |u-t|≤δ)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    |unnormalizedSourceRow G H e u-unnormalizedSourceRow G H d t| ≤
      L*Real.pi*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+
        δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)+2*δ*(Real.pi+Real.pi^2*κ/2)) := by
  let W := fun s => Real.exp (-(G s))*kernelW e u s (G s)-Real.exp (-(G s))*kernelW d t s (G s)
  let V := fun s => H s*(Real.exp (-(G s))*kernelU s (G s))
  have hW : IntervalIntegrable W volume 0 Real.pi :=
    (weightedBoundary_intervalIntegrable hG he hu h0 hY).sub
      (weightedBoundary_intervalIntegrable hG hd ht h0 hY)
  have hV : IntervalIntegrable V volume 0 Real.pi := weighted_source_U_integrable hG hH hL h0 hcone hh
  have hVb := weighted_source_U_L1_bound hG hH hL h0 hcone hh
  have hL1 := weighted_kernelW_L1_bound hG hG hd he ht hu hδ hde htu h0 h0 hY hY (fun s _ => by simpa using hδ.le)
  have hJ : IntervalIntegrable (fun s => H s*W s) volume 0 Real.pi := by
    have hA := weighted_source_W_integrable hG hH he hu hL h0 hY hcone hh
    have hB := weighted_source_W_integrable hG hH hd ht hL h0 hY hcone hh
    convert hA.sub hB using 1
    funext s
    dsimp only [W]
    ring
  have hJu : |∫ s in (0:ℝ)..Real.pi, H s*W s| ≤ L*Real.pi*
      (2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hB : IntervalIntegrable (fun s => (L*Real.pi)*|W s|) volume 0 Real.pi := hW.abs.const_mul _
    have hi : (∫ s in (0:ℝ)..Real.pi, |H s*W s|) ≤ ∫ s in (0:ℝ)..Real.pi, (L*Real.pi)*|W s| := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      apply integral_mono_ae hJ.abs.1 hB.1
      have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
      filter_upwards [hAE] with s hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hh s hs).trans (mul_le_mul_of_nonneg_left hs.2 hL)) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
  have hCorr : |correctionH u-correctionH t|≤δ := by
    unfold correctionH
    rw [show 1-Real.exp (-u)-(1-Real.exp (-t))=-(Real.exp (-u)-Real.exp (-t)) by ring,abs_neg]
    exact (abs_exp_neg_sub_le hu ht).trans htu
  have hdI := source_tangent_intervalIntegrable hG hH hd ht hL h0 hY hcone hh
  have heI := source_tangent_intervalIntegrable hG hH he hu hL h0 hY hcone hh
  unfold unnormalizedSourceRow
  rw [← intervalIntegral.integral_sub heI hdI]
  have hEquiv : (fun s => H s*(Real.exp (-(G s))*kernelCorrected e u s (G s))-
      H s*(Real.exp (-(G s))*kernelCorrected d t s (G s))) =
      (fun s => H s*W s-2*(correctionH u-correctionH t)*V s) := by
    funext s
    dsimp only [W,V,kernelCorrected]
    ring
  rw [hEquiv,intervalIntegral.integral_sub hJ (hV.const_mul _),intervalIntegral.integral_const_mul]
  have hRest : |2*(correctionH u-correctionH t)*(∫ s in (0:ℝ)..Real.pi, V s)| ≤
      (2*δ)*(L*Real.pi*(Real.pi+Real.pi^2*κ/2)) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hCorr (by norm_num)) hVb (abs_nonneg _) (by positivity)
  refine ((abs_sub _ _).trans (add_le_add hJu hRest)).trans_eq ?_
  ring

theorem unnormalizedSourceRow_continuousOn {G H : ℝ → ℝ} {Y L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    ContinuousOn (fun p : ℝ × ℝ => unnormalizedSourceRow G H p.1 p.2)
      (Icc 0 Real.pi ×ˢ Ici 0) := by
  intro p hp
  apply (Metric.continuousWithinAt_iff).mpr
  intro ε hε
  let K := ∫ s in (0:ℝ)..Real.pi, kernelWEnvelope p.1 p.2 Y s
  let M := Real.pi+Real.pi^2*κ/2
  let F := fun δ : ℝ => L*Real.pi*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*K+2*δ*M)
  have hδ0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hδ0.const_mul 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by norm_num) (show 0<x from hx)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [F,Function.comp_apply,mul_zero,zero_mul,add_zero] using
      (((((hδ0.const_mul 2).mul_const Real.pi).add ((logKernelL1Modulus_zero.comp h2).const_mul 4)).add
        (hδ0.mul_const K)).add ((hδ0.const_mul 2).mul_const M)).const_mul (L*Real.pi)
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hFδ⟩ := (hpos.and (hF.eventually_lt_const hε)).exists
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hdist₁ : |q.1-p.1| ≤ δ := by
    have hh := (show dist q.1 p.1 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_left _ _)
    rw [Real.dist_eq] at hh
    exact hh.trans hdist.le
  have hdist₂ : |q.2-p.2| ≤ δ := by
    have hh := (show dist q.2 p.2 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_right _ _)
    rw [Real.dist_eq] at hh
    exact hh.trans hdist.le
  rw [Real.dist_eq]
  exact (source_row_difference_bound hG hH hp.1 hq.1 hp.2 hq.2 hL hδ
    hdist₁ hdist₂ h0 hY hcone hh).trans_lt hFδ

theorem sourceRow_continuousOn_positive {G H : ℝ → ℝ} {Y L κ : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤κ*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    ContinuousOn (fun d => sourceDerivativeRow G H d (G d)) (Ioc 0 Real.pi) := by
  have hh' : ContinuousOn (fun d => unnormalizedSourceRow G H d (G d)) (Ioc 0 Real.pi) := by
    apply (unnormalizedSourceRow_continuousOn hG hH hL h0 hY hcone hh).comp (continuousOn_id.prodMk hc)
    intro d hd
    exact ⟨⟨hd.1.le,hd.2⟩,h0 d hd⟩
  have hd : ContinuousOn (fun d => Real.pi/d) (Ioc 0 Real.pi) :=
    continuousOn_const.div continuousOn_id (fun d hd => ne_of_gt hd.1)
  have hw : ContinuousOn endpointWeight (Ioc 0 Real.pi) :=
    continuousOn_const.add (hd.log (fun d hd => (div_pos Real.pi_pos hd.1).ne'))
  have hden : ContinuousOn (fun d => 4*Real.pi*d^2*endpointWeight d) (Ioc 0 Real.pi) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hw
  have hne (d : ℝ) (hd : d∈Ioc 0 Real.pi) : 4*Real.pi*d^2*endpointWeight d≠0 := by
    have hl := endpointWeight_ge_one (⟨d,hd.1.le,hd.2⟩ : PhaseInterval) hd.1
    exact ne_of_gt (mul_pos (by have := hd.1; positivity) (by linarith))
  exact (continuousOn_const.div hden hne).mul hh'

theorem sourceRow_norm_le_mass {G H : ℝ → ℝ} {Y L d t : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (hd' : 0<d) (ht : 0≤t) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s) :
    |sourceDerivativeRow G H d t| ≤ (L/5)*normalizedSourceMass G d t := by
  let K := fun s => Real.exp (-(G s))*kernelCorrected d t s (G s)
  let M := sourceRowMassDensity G d t
  have hI : IntervalIntegrable (fun s => H s*K s) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG hH hd ht hL h0 hY hcone hh
  have hM : IntervalIntegrable M volume 0 Real.pi := by
    apply IntervalIntegrable.abs
    apply source_tangent_intervalIntegrable hG (H:=fun s : ℝ => 5*s)
       (measurable_const.mul measurable_id) (d:=d) (t:=t) (Y:=Y) (κ:=5) (L:=5) hd ht (by norm_num) h0 hY hcone
    intro s hs
    rw [abs_of_nonneg (by have := hs.1; positivity)]
  have hint : |∫ s in (0:ℝ)..Real.pi, H s*K s| ≤ (L/5)*(∫ s in (0:ℝ)..Real.pi, M s) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_mono_ae hI.abs.1 (hM.const_mul _).1
    have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
    filter_upwards [hAE] with s hs
    change |H s*K s| ≤ (L/5)*|(5*s)*K s|
    rw [abs_mul (H s) (K s), abs_mul (5*s) (K s),abs_of_nonneg (show 0≤5*s by have := hs.1; positivity)]
    rw [show (L/5)*((5*s)*|K s|)=(L*s)*|K s| by ring]
    exact mul_le_mul_of_nonneg_right (hh s hs) (abs_nonneg _)
  have hLw := endpointWeight_ge_one (⟨d,hd⟩ : PhaseInterval) hd'
  have hposL : 0<endpointWeight d := by linarith
  unfold sourceDerivativeRow normalizedSourceMass
  rw [abs_mul,abs_of_pos (by positivity : 0<1/(4*Real.pi*d^2*endpointWeight d))]
  change 1/(4*Real.pi*d^2*endpointWeight d)*|∫ s in (0:ℝ)..Real.pi, H s*K s| ≤ _
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  field_simp [hd'.ne',hposL.ne',Real.pi_ne_zero]
  ring

theorem sourceDerivativeRow_corner_limit {G H : ℝ → ℝ} {Y L : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d => sourceDerivativeRow G H d (G d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hmass := normalizedSourceMass_corner_limit hG h0 hY hcone h
  have hhMass := hmass.const_mul (L/5)
  simp only [mul_zero] at hhMass
  refine squeeze_zero_norm' ?_ hhMass
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds]
    with d hd hdp
  have hp : 0<d := hd
  rw [Real.norm_eq_abs]
  exact sourceRow_norm_le_mass hG hH ⟨hp.le,hdp.le⟩ hp (h0 d ⟨hp,hdp.le⟩) hL h0 hY hcone hh

noncomputable def continuousSourceRow (G H : ℝ → ℝ) (d : ℝ) : ℝ :=
  if d=0 then 0 else sourceDerivativeRow G H d (G d)

theorem continuousSourceRow_continuousOn {G H : ℝ → ℝ} {Y L : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hL : 0≤L)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hh : ∀ s∈Ioc 0 Real.pi, |H s|≤L*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ContinuousOn (continuousSourceRow G H) (Icc 0 Real.pi) := by
  have hs : Icc (0:ℝ) Real.pi = insert 0 (Ioc 0 Real.pi) := by
    ext d
    constructor
    · intro hd
      rcases eq_or_lt_of_le hd.1 with h | h
      · exact mem_insert_iff.mpr (Or.inl h.symm)
      · exact mem_insert_of_mem _ ⟨h,hd.2⟩
    · rintro (h|h)
      · exact h.symm ▸ ⟨le_rfl,Real.pi_pos.le⟩
      · exact ⟨h.1.le,h.2⟩
  rw [hs]
  intro d hd
  rw [continuousWithinAt_insert]
  rcases mem_insert_iff.mp hd with rfl|hd
  · have hh := sourceDerivativeRow_corner_limit hG hH hL h0 hY hcone hh h
    change Tendsto _ _ (𝓝 (continuousSourceRow G H 0))
    rw [continuousSourceRow,if_pos rfl]
    apply (hh.mono_left (nhdsWithin_mono 0 (fun _ hx => hx.1))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [continuousSourceRow,ne_of_gt (show x∈Ioc (0:ℝ) Real.pi from hx).1]
  · have hh := sourceRow_continuousOn_positive hG hH hL hc h0 hY hcone hh d hd
    exact hh.congr (fun x hx => by simp [continuousSourceRow,hx.1.ne']) (by simp [continuousSourceRow,hd.1.ne'])

#print axioms weighted_source_U_integrable
#print axioms source_row_difference_bound
#print axioms sourceRow_continuousOn_positive
#print axioms sourceRow_norm_le_mass
#print axioms continuousSourceRow_continuousOn
end VortexM2
