import VortexM2.LogShiftIntegral
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem abs_sin_delta_le (a b : ℝ) : |Real.sin b-Real.sin a| ≤ |b-a| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : 0<(2:ℝ))]
  have h := mul_le_mul (Real.abs_sin_le_abs (x:=(b-a)/2))
    (Real.abs_cos_le_one ((b+a)/2)) (abs_nonneg _) (abs_nonneg _)
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2 by norm_num)
  rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))] at h'
  rw [mul_one,show 2*(|b-a|/2)=|b-a| by ring] at h'
  simpa only [mul_assoc] using h'

theorem heightAmp_angular_shift (a b v : ℝ) :
    heightAmp b v ≤ heightAmp a v + |b-a|/2 := by
  let z : ℂ := ⟨Real.sinh (v/2),Real.sin (a/2)⟩
  let w : ℂ := ⟨0,Real.sin (b/2)-Real.sin (a/2)⟩
  have hw : ‖w‖ = |Real.sin (b/2)-Real.sin (a/2)| := by
    change ‖(⟨0,Real.sin (b/2)-Real.sin (a/2)⟩ : ℂ)‖ = _
    simp [Complex.norm_def,Complex.normSq_apply,Real.sqrt_sq_eq_abs,←pow_two]
  have hz : (⟨Real.sinh (v/2),Real.sin (b/2)⟩ : ℂ) = z+w := by
    apply Complex.ext <;> simp [z,w]
  have h := abs_sin_delta_le (a/2) (b/2)
  rw [show b/2-a/2=(b-a)/2 by ring, abs_div, abs_of_pos (by norm_num : 0<(2:ℝ))] at h
  unfold heightAmp
  rw [hz]
  exact (norm_add_le z w).trans (add_le_add_left (hw ▸ h) _)

theorem heightAmp_angular_floor {a : ℝ} (ha : 0<a) (h₂ : a<2*Real.pi) (v : ℝ) :
    min a (2*Real.pi-a)/6 ≤ heightAmp a v := by
  let q := min a (2*Real.pi-a)
  have hq : 0<q := lt_min ha (by linarith)
  have hqπ : q≤Real.pi := by
    by_cases h : a≤Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hs : Real.sin (q/2)=Real.sin (a/2) := by
    by_cases h : a≤Real.pi
    · rw [show q=a from min_eq_left (by linarith)]
    · rw [show q=2*Real.pi-a from min_eq_right (by linarith),
        show (2*Real.pi-a)/2=Real.pi-a/2 by ring,Real.sin_pi_sub]
  have hub : q/2≤2 := by linarith [Real.pi_lt_four]
  have hrat := sin_ge_ratio (show 0≤q/2 by positivity) hub
  have hl : q/6≤(q/2)/(1+q/2) := by
    apply (le_div_iff₀ (show 0<1+q/2 by positivity)).mpr
    nlinarith [mul_nonneg hq.le (show 0≤2-q/2 by linarith)]
  have hs0 : 0≤Real.sin (q/2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  exact hl.trans (hrat.trans (by
    have h := heightAmp_abs_sin_le a v
    rwa [←hs,abs_of_nonneg hs0] at h))

theorem log_kernelN_angular_shift_one_sided {a b : ℝ}
    (ha : 0<a) (ha₂ : a<2*Real.pi) (hb : 0<b) (hb₂ : b<2*Real.pi) (v : ℝ) :
    Real.log (kernelN b v)-Real.log (kernelN a v) ≤
      2*Real.log (1+3*|b-a|/(min a (2*Real.pi-a))) := by
  let q := min a (2*Real.pi-a)
  have hq : 0<q := lt_min ha (by linarith)
  have hqa := heightAmp_angular_floor ha ha₂ v
  have hqb := heightAmp_angular_floor hb hb₂ v
  have hp0 : 0<heightAmp a v := (show 0<q/6 by positivity).trans_le hqa
  have hp1 : 0<heightAmp b v := (show 0< min b (2*Real.pi-b)/6 by
    have hbp : 0<min b (2*Real.pi-b) := lt_min hb (by linarith)
    positivity).trans_le hqb
  have hΔ : 0≤3*|b-a|/q := by positivity
  have hrel : |b-a|/2≤(3*|b-a|/q)*heightAmp a v := by
    have h := mul_le_mul_of_nonneg_left hqa hΔ
    rw [show (3*|b-a|/q)*(q/6)=|b-a|/2 by field_simp [hq.ne']; ring] at h
    exact h
  have h := (heightAmp_angular_shift a b v).trans (add_le_add_left hrel _)
  have hn : 0<1+3*|b-a|/q := by linarith
  have hh := Real.log_le_log hp1 (show heightAmp b v≤(1+3*|b-a|/q)*heightAmp a v by linarith)
  rw [Real.log_mul hn.ne' hp0.ne'] at hh
  rw [kernelN_as_amplitude, kernelN_as_amplitude,
    Real.log_mul (by norm_num) (pow_ne_zero _ hp0.ne'),
    Real.log_mul (by norm_num) (pow_ne_zero _ hp1.ne'), Real.log_pow, Real.log_pow]
  norm_num
  linarith

noncomputable def periodicGap (a : ℝ) : ℝ := min |a| (2*Real.pi-|a|)

theorem log_kernelN_joint_shift {a b : ℝ}
    (ha : 0 < |a|) (ha₂ : |a| < 2*Real.pi) (hb : 0 < |b|) (hb₂ : |b| < 2*Real.pi) (v w : ℝ) :
    |Real.log (kernelN b (v+w))-Real.log (kernelN a v)| ≤
      2*|w|+2*Real.log (1+|w|/periodicGap b)+
      (2*Real.log (1+3*|b-a|/periodicGap a)+2*Real.log (1+3*|b-a|/periodicGap b)) := by
  have he (x y : ℝ) : kernelN |x| y=kernelN x y := by simp [kernelN,Real.cos_abs]
  have g₁ : 0<periodicGap a := lt_min ha (by linarith)
  have g₂ : 0<periodicGap b := lt_min hb (by linarith)
  have hd : |(|b|-|a|)|≤|b-a| := abs_abs_sub_abs_le_abs_sub b a
  have hbD := log_kernelN_angular_shift_one_sided ha ha₂ hb hb₂ v
  have haD := log_kernelN_angular_shift_one_sided hb hb₂ ha ha₂ v
  rw [he,he] at hbD haD
  rw [abs_sub_comm (|a|) (|b|)] at haD
  have hm (g : ℝ) (hg : 0<g) :
      Real.log (1+3*|(|b|-|a|)|/g) ≤ Real.log (1+3*|b-a|/g) := by
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) hg.le) _
  have h1 := hbD.trans (mul_le_mul_of_nonneg_left (hm (periodicGap a) g₁) (by norm_num))
  have h2 := haD.trans (mul_le_mul_of_nonneg_left (hm (periodicGap b) g₂) (by norm_num))
  have hnp₁ : 0≤Real.log (1+3*|b-a|/periodicGap a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hnp₂ : 0≤Real.log (1+3*|b-a|/periodicGap b) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hs := log_kernelN_height_shift_periodic hb hb₂ v w
  rw [he,he] at hs
  have ht := abs_add_le (Real.log (kernelN b (v+w))-Real.log (kernelN b v))
    (Real.log (kernelN b v)-Real.log (kernelN a v))
  rw [sub_add_sub_cancel] at ht
  refine ht.trans (add_le_add hs ?_)
  rw [abs_le]
  constructor <;> linarith

theorem log_periodic_gap_phase_bound {r c : ℝ} (hr : 0<r) (hc : |c|≤Real.pi)
    (hphase : ∀ s ∈ Ioc 0 Real.pi, |s-c|≤2*Real.pi) :
    IntervalIntegrable (fun s => Real.log (1+r/periodicGap (s-c))) volume 0 Real.pi ∧
    (∫ s in (0:ℝ)..Real.pi, Real.log (1+r/periodicGap (s-c))) ≤
      6*(∫ s in (0:ℝ)..(4*Real.pi), Real.log (1+r/s)) := by
  let f : ℝ → ℝ := fun s => Real.log (1+r/periodicGap (s-c))
  let A : ℝ → ℝ → ℝ := fun z s => Real.log (1+r/|s-z|)
  have hAc (z : ℝ) (hz : |z|≤3*Real.pi) :
      IntervalIntegrable (A z) volume 0 Real.pi ∧
      (∫ s in (0:ℝ)..Real.pi, A z s)≤2*(∫ s in (0:ℝ)..(4*Real.pi), Real.log (1+r/s)) :=
    log_abs_shift_phase_bound hr hz
  have hcc : |c|≤3*Real.pi := hc.trans (by linarith [Real.pi_pos])
  have hcM : |c-2*Real.pi|≤3*Real.pi := by
    have h := abs_sub_le c 0 (2*Real.pi)
    have hp : 0≤2*Real.pi := by positivity
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hp] at h
    linarith
  have hcP : |c+2*Real.pi|≤3*Real.pi := by
    have h := abs_add_le c (2*Real.pi)
    rw [abs_of_nonneg (by positivity : 0≤2*Real.pi)] at h
    linarith
  let B := fun s => A c s+A (c-2*Real.pi) s+A (c+2*Real.pi) s
  have hI : IntervalIntegrable B volume 0 Real.pi :=
    (((hAc _ hcc).1.add (hAc _ hcM).1).add (hAc _ hcP).1)
  have hA0 (z s : ℝ) : 0≤A z s := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hm (s : ℝ) (hs : s∈Ioc 0 Real.pi) : 0≤f s ∧ f s≤B s := by
    have hP := hphase s hs
    have hgap : 0≤periodicGap (s-c) := le_min (abs_nonneg _) (by linarith)
    refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)),?_⟩
    by_cases h : |s-c|≤2*Real.pi-|s-c|
    · change Real.log (1+r/periodicGap (s-c))≤_
      rw [periodicGap,min_eq_left h]
      change A c s≤_
      dsimp only [B]
      linarith [hA0 (c-2*Real.pi) s,hA0 (c+2*Real.pi) s]
    · change Real.log (1+r/periodicGap (s-c))≤_
      rw [periodicGap,min_eq_right (le_of_not_ge h)]
      by_cases hsC : 0≤s-c
      · have he : 2*Real.pi-|s-c|=|s-(c+2*Real.pi)| := by
          rw [abs_of_nonneg hsC,abs_of_nonpos (by rw [abs_of_nonneg hsC] at hP; linarith :
              s-(c+2*Real.pi)≤0)]
          ring
        rw [he]
        change A (c+2*Real.pi) s≤_
        dsimp only [B]
        linarith [hA0 c s,hA0 (c-2*Real.pi) s]
      · have hsC' := le_of_not_ge hsC
        have he : 2*Real.pi-|s-c|=|s-(c-2*Real.pi)| := by
          rw [abs_of_nonpos hsC',abs_of_nonneg (by
            rw [abs_of_nonpos hsC'] at hP
            linarith : 0≤s-(c-2*Real.pi))]
          ring
        rw [he]
        change A (c-2*Real.pi) s≤_
        dsimp only [B]
        linarith [hA0 c s,hA0 (c+2*Real.pi) s]
  have hM : Measurable f := by
    dsimp only [f,periodicGap]
    fun_prop
  have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hfi : IntervalIntegrable f volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    refine hI.1.mono' hM.aestronglyMeasurable ?_
    exact hAE.mono (fun s hs => by rw [Real.norm_eq_abs,abs_of_nonneg (hm s hs).1]; exact (hm s hs).2)
  refine ⟨hfi,?_⟩
  have hB : (∫ s in (0:ℝ)..Real.pi, f s)≤∫ s in (0:ℝ)..Real.pi, B s := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_mono_ae hfi.1 hI.1 (hAE.mono (fun s hs => (hm s hs).2))
  refine hB.trans ?_
  dsimp only [B]
  rw [intervalIntegral.integral_add ((hAc _ hcc).1.add (hAc _ hcM).1) (hAc _ hcP).1,
    intervalIntegral.integral_add (hAc _ hcc).1 (hAc _ hcM).1]
  linarith [(hAc _ hcc).2,(hAc _ hcM).2,(hAc _ hcP).2]

noncomputable def logShiftMass (r : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..(4*Real.pi), Real.log (1+r/s)

noncomputable def logKernelL1Modulus (δ : ℝ) : ℝ :=
  2*Real.pi*δ+12*logShiftMass δ+24*logShiftMass (3*δ)

theorem logKernelL1Modulus_zero :
    Tendsto logKernelL1Modulus (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h3 : Tendsto (fun δ : ℝ => 3*δ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using h0.const_mul 3,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by norm_num) (show 0<x from hx)
  have hI : Tendsto logShiftMass (𝓝[>] (0:ℝ)) (𝓝 0) :=
    log_shift_integral_tendsto_zero (by positivity)
  simpa only [logKernelL1Modulus, Function.comp_apply,mul_zero,add_zero] using
    (((h0.const_mul (2*Real.pi)).add (hI.const_mul 12)).add ((hI.comp h3).const_mul 24))

theorem log_kernel_phase_L1_bound_core {c d δ : ℝ} {v w : ℝ → ℝ}
    (hc : |c|≤Real.pi) (hd : |d|≤Real.pi)
    (hδ : 0<δ) (hcd : |d-c|≤δ) (hv : Measurable v) (hw : Measurable w)
    (hvw : ∀ s ∈ Ioc 0 Real.pi, |w s-v s|≤δ) :
    IntervalIntegrable (fun s => |Real.log (kernelN (s-d) (w s))-Real.log (kernelN (s-c) (v s))|)
      volume 0 Real.pi ∧
    (∫ s in (0:ℝ)..Real.pi,
      |Real.log (kernelN (s-d) (w s))-Real.log (kernelN (s-c) (v s))|)
      ≤ logKernelL1Modulus δ := by
  let P := fun r z s => Real.log (1+r/periodicGap (s-z))
  let f := fun s => |Real.log (kernelN (s-d) (w s))-Real.log (kernelN (s-c) (v s))|
  let B := fun s => (2*δ+2*P δ d s)+(2*P (3*δ) c s+2*P (3*δ) d s)
  have hp (e : ℝ) (he : |e|≤Real.pi) (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |s-e|≤2*Real.pi := by
    rcases abs_le.mp he with ⟨h₁,h₂⟩
    exact abs_le.mpr ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2]⟩
  have hb (r e : ℝ) (hr : 0<r) (he : |e|≤Real.pi) :=
    log_periodic_gap_phase_bound hr he (hp e he)
  have hD : 0<3*δ := by positivity
  have h₁ := (hb δ d hδ hd).1.const_mul 2
  have h₂ := (hb (3*δ) c hD hc).1.const_mul 2
  have h₃ := (hb (3*δ) d hD hd).1.const_mul 2
  have hC : IntervalIntegrable (fun _ : ℝ => 2*δ) volume 0 Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hB : IntervalIntegrable B volume 0 Real.pi := (hC.add h₁).add (h₂.add h₃)
  have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  have hne (q : ℝ) : ∀ᵐ s ∂μ, s≠q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff,setOf_eq_eq_singleton] using measure_singleton q)
  have hBound : ∀ᵐ s ∂μ, f s≤B s := by
    filter_upwards [hAE,hne c,hne d,hne Real.pi] with s hs hsc hsd hsπ
    have hstrict (e : ℝ) (he : |e|≤Real.pi) : |s-e| < 2*Real.pi := by
      have hs' := lt_of_le_of_ne hs.2 hsπ
      rcases abs_le.mp he with ⟨h₁,h₂⟩
      exact abs_lt.mpr ⟨by linarith [hs.1,Real.pi_pos],by linarith⟩
    have ha : 0 < |s-c| := abs_pos.mpr (sub_ne_zero.mpr hsc)
    have hac := hstrict c hc
    have hb' : 0 < |s-d| := abs_pos.mpr (sub_ne_zero.mpr hsd)
    have hbd := hstrict d hd
    have hga : 0<periodicGap (s-c) := lt_min ha (by linarith)
    have hgb : 0<periodicGap (s-d) := lt_min hb' (by linarith)
    have hj := log_kernelN_joint_shift ha hac hb' hbd (v s) (w s-v s)
    rw [show v s+(w s-v s)=w s by ring,
      show s-d-(s-c)=-(d-c) by ring,abs_neg] at hj
    have hlog (g n m : ℝ) (hg : 0<g) (hn : 0≤n) (hm : n≤m) :
        Real.log (1+n/g)≤Real.log (1+m/g) := by
      apply Real.log_le_log (by positivity)
      exact add_le_add_left (div_le_div_of_nonneg_right hm hg.le) _
    have hwd := hlog (periodicGap (s-d)) _ _ hgb (abs_nonneg _) (hvw s hs)
    have hda := hlog (periodicGap (s-c)) (3*|d-c|) (3*δ) hga (by positivity) (by linarith)
    have hdb := hlog (periodicGap (s-d)) (3*|d-c|) (3*δ) hgb (by positivity) (by linarith)
    change f s ≤ B s
    dsimp only [f]
    dsimp only [B,P]
    linarith [hvw s hs]
  have hM : Measurable f := by
    unfold f kernelN
    fun_prop
  have hi : IntervalIntegrable f volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    refine hB.1.mono' hM.aestronglyMeasurable ?_
    exact hBound.mono (fun s hs => by simpa only [f,Real.norm_eq_abs,abs_abs] using hs)
  have hm : (∫ s in (0:ℝ)..Real.pi, f s) ≤ ∫ s in (0:ℝ)..Real.pi, B s := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_mono_ae hi.1 hB.1 hBound
  refine ⟨hi,hm.trans ?_⟩
  dsimp only [B]
  rw [intervalIntegral.integral_add (hC.add h₁) (h₂.add h₃),intervalIntegral.integral_add hC h₁,
    intervalIntegral.integral_add h₂ h₃]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  have h₂a := (hb δ d hδ hd).2
  have h₂b := (hb (3*δ) c hD hc).2
  have h₂c := (hb (3*δ) d hD hd).2
  change (∫ s in (0:ℝ)..Real.pi, P δ d s)≤6*logShiftMass δ at h₂a
  change (∫ s in (0:ℝ)..Real.pi, P (3*δ) c s)≤6*logShiftMass (3*δ) at h₂b
  change (∫ s in (0:ℝ)..Real.pi, P (3*δ) d s)≤6*logShiftMass (3*δ) at h₂c
  unfold logKernelL1Modulus
  linarith

#print axioms log_kernelN_angular_shift_one_sided
#print axioms log_kernelN_joint_shift
#print axioms log_periodic_gap_phase_bound
#print axioms logKernelL1Modulus_zero
#print axioms log_kernel_phase_L1_bound_core
end VortexM2
