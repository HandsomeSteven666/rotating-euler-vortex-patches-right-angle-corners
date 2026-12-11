import VortexM2.AngularShift
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |Real.exp (-x)-Real.exp (-y)|≤|x-y| := by
  wlog h : y≤x generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)) (Real.exp (-y)),abs_sub_comm x y]
    exact this hy hx (le_of_not_ge h)
  have hxy : 0≤x-y := by linarith
  have he := Real.add_one_le_exp (-(x-y))
  have h₁ : Real.exp (-y)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-x)≤Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonneg hxy]
  have h₃ := mul_le_mul_of_nonneg_left he (Real.exp_pos (-y)).le
  rw [←Real.exp_add,show -y+ -(x-y) = -x by ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₁ hxy
  linarith

theorem weighted_kernelW_L1_bound {G H : ℝ → ℝ} {d e t u δ Y : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (he : e∈Icc 0 Real.pi)
    (ht : 0≤t) (hu : 0≤u) (hδ : 0<δ) (hde : |e-d|≤δ) (htu : |u-t|≤δ)
    (hg0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hh0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hgY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hhY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGH : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤δ) :
    (∫ s in (0:ℝ)..Real.pi,
      |Real.exp (-(H s))*kernelW e u s (H s)-Real.exp (-(G s))*kernelW d t s (G s)|) ≤
      2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s) := by
  let A := fun s => |Real.log (kernelN s (H s))-Real.log (kernelN s (G s))|
  let B := fun s => |Real.log (kernelDminus e u s (H s))-Real.log (kernelDminus d t s (G s))|
  let C := fun s => |Real.log (kernelDplus e u s (H s))-Real.log (kernelDplus d t s (G s))|
  let W := fun s => Real.exp (-(H s))*kernelW e u s (H s)-Real.exp (-(G s))*kernelW d t s (G s)
  let D := fun s => (2*δ+2*A s)+(B s+C s)+δ*kernelWEnvelope d t Y s
  have h2 : 0<2*δ := by positivity
  have htcomp : ∀ s∈Ioc 0 Real.pi, |(u-H s)-(t-G s)|≤2*δ := by
    intro s hs
    rw [show (u-H s)-(t-G s)=(u-t)-(H s-G s) by ring]
    exact (abs_sub _ _).trans (by linarith [hGH s hs])
  have hAp := log_kernel_phase_L1_bound_core (c:=0) (d:=0)
    (by simpa using Real.pi_pos.le) (by simpa using Real.pi_pos.le)
    h2 (by simpa using h2.le) hG hH (fun s hs => (hGH s hs).trans (by linarith))
  have hBp := log_kernel_phase_L1_bound_core
    (by simpa [abs_of_nonneg hd.1] using hd.2) (by simpa [abs_of_nonneg he.1] using he.2)
    h2 (hde.trans (by linarith)) (measurable_const.sub hG) (measurable_const.sub hH) htcomp
  have hCp := log_kernel_phase_L1_bound_core (c := -d) (d := -e)
    (by simpa [abs_of_nonneg hd.1] using hd.2) (by simpa [abs_of_nonneg he.1] using he.2)
    h2 (by rw [show -e- -d=-(e-d) by ring,abs_neg]; exact hde.trans (by linarith))
    (measurable_const.sub hG) (measurable_const.sub hH) htcomp
  have hAi : IntervalIntegrable A volume 0 Real.pi := by simpa [A] using hAp.1
  have hBi : IntervalIntegrable B volume 0 Real.pi := hBp.1
  have hCi : IntervalIntegrable C volume 0 Real.pi := by
    simpa only [C,kernelDplus,kernelN,sub_neg_eq_add] using hCp.1
  have hWI : IntervalIntegrable W volume 0 Real.pi :=
    (weightedBoundary_intervalIntegrable hH he hu hh0 hhY).sub
      (weightedBoundary_intervalIntegrable hG hd ht hg0 hgY)
  have hEi := (kernelWEnvelope_intervalIntegrable d t Y).const_mul δ
  have hConst : IntervalIntegrable (fun _ : ℝ => 2*δ) volume 0 Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hDI : IntervalIntegrable D volume 0 Real.pi := ((hConst.add (hAi.const_mul 2)).add (hBi.add hCi)).add hEi
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hne (q : ℝ) : ∀ᵐ s ∂μ, s≠q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff,setOf_eq_eq_singleton] using measure_singleton q)
  have hle : ∀ᵐ s ∂μ, |W s|≤D s := by
    filter_upwards [hAE,hne d,hne (2*Real.pi-d)] with s hs hsd hsp
    let X := kernelW e u s (H s)
    let Z := kernelW d t s (G s)
    have hz : |Z|≤kernelWEnvelope d t Y s :=
      kernelW_abs_le_envelope hd hs hsd hsp ht (by simp [abs_of_nonneg ht]) (hg0 s hs) (hgY s hs)
    have htp : |2*(u-t)|≤2*δ := by
      simp only [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      exact mul_le_mul_of_nonneg_left htu (by norm_num)
    let a := Real.log (kernelN s (H s))-Real.log (kernelN s (G s))
    let b := Real.log (kernelDminus e u s (H s))-Real.log (kernelDminus d t s (G s))
    let c := Real.log (kernelDplus e u s (H s))-Real.log (kernelDplus d t s (G s))
    have hXZ : |X-Z|≤(2*δ+2*A s)+(B s+C s) := by
      have hx : X-Z=(2*(u-t)+2*a)-(b+c) := by dsimp [X,Z,a,b,c,kernelW]; ring
      rw [hx]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans ?_
      simp only [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))] at htp ⊢
      dsimp only [A,B,C,a,b,c]
      linarith
    have hExp : Real.exp (-(H s))≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hh0 s hs])
    have hE : |Real.exp (-(H s))-Real.exp (-(G s))|≤δ :=
      (abs_exp_neg_sub_le (hh0 s hs) (hg0 s hs)).trans (hGH s hs)
    have heq : W s = Real.exp (-(H s))*(X-Z)+(Real.exp (-(H s))-Real.exp (-(G s)))*Z := by dsimp [W,X,Z]; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hExp).trans hXZ
    · rw [abs_mul]
      exact mul_le_mul hE hz (abs_nonneg _) hδ.le
  have hint : (∫ s in (0:ℝ)..Real.pi, |W s|)≤ ∫ s in (0:ℝ)..Real.pi, D s := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_mono_ae hWI.abs.1 hDI.1 hle
  have hD : (∫ s in (0:ℝ)..Real.pi, D s) ≤
       2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s) := by
    dsimp only [D]
    rw [intervalIntegral.integral_add ((hConst.add (hAi.const_mul 2)).add (hBi.add hCi)) hEi,
      intervalIntegral.integral_add (hConst.add (hAi.const_mul 2)) (hBi.add hCi),
      intervalIntegral.integral_add hConst (hAi.const_mul 2),
      intervalIntegral.integral_add hBi hCi]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    have aa : (∫ s in (0:ℝ)..Real.pi, A s) ≤ logKernelL1Modulus (2*δ) := by simpa [A] using hAp.2
    have bb : (∫ s in (0:ℝ)..Real.pi, B s) ≤ logKernelL1Modulus (2*δ) := hBp.2
    have cc : (∫ s in (0:ℝ)..Real.pi, C s) ≤ logKernelL1Modulus (2*δ) := by simpa only [C,kernelDplus,kernelN,sub_neg_eq_add] using hCp.2
    linarith
  exact hint.trans hD

theorem boundaryMultiplier_shift_bound {G H : ℝ → ℝ} {d e t u δ Y : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (he : e∈Icc 0 Real.pi)
    (ht : 0≤t) (hu : 0≤u) (hδ : 0<δ) (hde : |e-d|≤δ) (htu : |u-t|≤δ)
    (hg0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hh0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hgY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hhY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGH : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤δ) :
    |boundaryMultiplier H e u-boundaryMultiplier G d t| ≤ (1/(4*Real.pi))*
      (2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)) := by
  have hD := weighted_kernelW_L1_bound hG hH hd he ht hu hδ hde htu hg0 hh0 hgY hhY hGH
  unfold boundaryMultiplier
  rw [←mul_sub, ←intervalIntegral.integral_sub
    (weightedBoundary_intervalIntegrable hH he hu hh0 hhY)
    (weightedBoundary_intervalIntegrable hG hd ht hg0 hgY),
    abs_mul,abs_of_nonneg (by positivity : 0≤1/(4*Real.pi))]
  exact mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans hD) (by positivity)

theorem boundaryMultiplier_continuousOn {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y) :
    ContinuousOn (fun p : ℝ × ℝ => boundaryMultiplier G p.1 p.2)
      (Icc 0 Real.pi ×ˢ Ici 0) := by
  intro p hp
  apply (Metric.continuousWithinAt_iff).mpr
  intro ε hε
  let K := ∫ s in (0:ℝ)..Real.pi, kernelWEnvelope p.1 p.2 Y s
  let F := fun δ : ℝ => (1/(4*Real.pi))*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*K)
  have hδ0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hδ0.const_mul 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by norm_num) (show 0<x from hx)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [F,Function.comp_apply,mul_zero,zero_mul,add_zero] using
      ((((hδ0.const_mul 2).mul_const Real.pi).add ((logKernelL1Modulus_zero.comp h2).const_mul 4)).add
        (hδ0.mul_const K)).const_mul (1/(4*Real.pi))
  have hε' := hF.eventually_lt_const hε
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hFδ⟩ := (hpos.and hε').exists
  have hδp : 0<δ := hδ
  refine ⟨δ,hδp,?_⟩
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
  exact (boundaryMultiplier_shift_bound hG hG hp.1 hq.1 hp.2 hq.2
    hδp hdist₁ hdist₂ h0 h0 hY hY (fun s _ => by simpa using hδp.le)).trans_lt hFδ

theorem normalized_boundaryMultiplier_continuousOn {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y) :
    ContinuousOn (fun d => boundaryMultiplier G d (G d)/(d*endpointWeight d))
      (Ioc 0 Real.pi) := by
  have hh : ContinuousOn (fun d => boundaryMultiplier G d (G d)) (Ioc 0 Real.pi) := by
    apply (boundaryMultiplier_continuousOn hG h0 hY).comp (continuousOn_id.prodMk hc)
    intro d hd
    exact ⟨⟨hd.1.le,hd.2⟩,h0 d hd⟩
  have hd : ContinuousOn (fun d => Real.pi/d) (Ioc 0 Real.pi) :=
    continuousOn_const.div continuousOn_id (fun d hd => ne_of_gt hd.1)
  have hw : ContinuousOn endpointWeight (Ioc 0 Real.pi) :=
    continuousOn_const.add (hd.log (fun d hd => (div_pos Real.pi_pos hd.1).ne'))
  refine hh.div (continuousOn_id.mul hw) (fun d hd => ?_)
  have hl := endpointWeight_ge_one (⟨d,hd.1.le,hd.2⟩ : PhaseInterval) hd.1
  exact mul_ne_zero hd.1.ne' (by linarith)

noncomputable def continuousNormalizedMultiplier (G : ℝ → ℝ) (d : ℝ) : ℝ :=
  if d=0 then 1/(2*Real.pi) else boundaryMultiplier G d (G d)/(d*endpointWeight d)

theorem continuousNormalizedMultiplier_continuousOn {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi)) (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s)
    (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ContinuousOn (continuousNormalizedMultiplier G) (Icc 0 Real.pi) := by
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
  · have hh := boundaryMultiplier_corner_limit hG hc h0 hY hcone h
    change Tendsto _ _ (𝓝 (continuousNormalizedMultiplier G 0))
    rw [continuousNormalizedMultiplier,if_pos rfl]
    apply (hh.mono_left (nhdsWithin_mono 0 (fun _ hx => hx.1))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [continuousNormalizedMultiplier,ne_of_gt (show x∈Ioc (0:ℝ) Real.pi from hx).1]
  · have hh := normalized_boundaryMultiplier_continuousOn hG hc h0 hY d hd
    exact hh.congr (fun x hx => by simp [continuousNormalizedMultiplier,hx.1.ne']) (by
      simp [continuousNormalizedMultiplier,hd.1.ne'])

theorem newCenter_multiplier_continuous (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    ContinuousOn (continuousNormalizedMultiplier G) (Icc 0 Real.pi) := by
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
  exact continuousNormalizedMultiplier_continuousOn hm hc.continuousOn (Y := 5*Real.pi)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim


#print axioms boundaryMultiplier_shift_bound
#print axioms boundaryMultiplier_continuousOn
#print axioms normalized_boundaryMultiplier_continuousOn
#print axioms continuousNormalizedMultiplier_continuousOn
#print axioms newCenter_multiplier_continuous
end VortexM2
