import VortexM2.SourceNearProfiles
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem residual_inner_profile_bound {s d t y z Y η : ℝ}
    (hd : d∈Icc 0 Real.pi) (hs : s∈Ioc 0 Real.pi) (ht : 0≤t)
    (hm : s≠d) (hp : s≠2*Real.pi-d)
    (hy0 : 0≤y) (hz0 : 0≤z) (hyY : y≤Y) (hzY : z≤Y)
    (hyc : y≤5*s) (hzc : z≤5*s) (hη : 0≤η) (hclose : |z-y|≤η*s) :
    |innerResidual d s z t-innerResidual d s y t| ≤
      η*(Real.pi*kernelWEnvelope d t Y s+2*correctionH t*(Real.pi+5*Real.pi^2/2)) := by
  let W := kernelWEnvelope d t Y s
  let U := 1+Real.pi^2*5/(2*s)
  let f := fun q => Real.exp (-q)*kernelCorrected d t s q
  obtain ⟨hN,hmN,hpN⟩ := regular_cos_angles hd hs hm hp
  have hWc : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun q =>
    (kernelW_deriv_source d t s q (kernelN_ne_of_cos_lt hN q)
      (kernelN_ne_of_cos_lt hmN (t-q)) (kernelN_ne_of_cos_lt hpN (t-q))).continuousAt
  have hUc : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt hN))
  have hf : Continuous f := (Real.continuous_exp.comp continuous_neg).mul
    (hWc.sub (continuous_const.mul hUc))
  have hnonW : 0≤W := kernelWEnvelope_nonneg d t Y s ht
  have hnonC : 0≤correctionH t := correctionH_nonneg_of_nonneg ht
  have hnonU : 0≤U := by dsimp only [U]; have := hs.1; positivity
  have hpt (q : ℝ) (hq : q∈uIoc y z) : ‖f q‖≤W+2*correctionH t*U := by
    have hqc : q∈uIcc y z := uIoc_subset_uIcc hq
    have hq0 : 0≤q := (le_min hy0 hz0).trans hqc.1
    have hqY : q≤Y := hqc.2.trans (max_le hyY hzY)
    have hq5 : q≤5*s := hqc.2.trans (max_le hyc hzc)
    have hqW := kernelW_abs_le_envelope hd hs hm hp ht (le_of_eq (abs_of_nonneg ht)) hq0 hqY
    have hqU := angular_integrand_conic_majorant hs.1 hs.2 hq0 hq5
    have hU0 : 0≤kernelU s q :=
      add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hq0) (kernelN_ne_of_cos_lt hN q |> fun _ =>
        sub_nonneg.mpr (hN.le.trans (Real.one_le_cosh q))))
    have he : Real.exp (-q)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have heq : f q = Real.exp (-q)*kernelW d t s q -(2*correctionH t)*(Real.exp (-q)*kernelU s q) := by
      dsimp only [f,kernelCorrected]
      ring
    rw [Real.norm_eq_abs,heq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hqW
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hqU (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hint
  have hE : (∫ q in (0:ℝ)..z, f q)-(∫ q in (0:ℝ)..y, f q) =∫ q in y..z, f q := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ:=volume) 0 y) (hf.intervalIntegrable (μ:=volume) y z), add_sub_cancel_left]
  change |(∫ q in (0:ℝ)..z, f q)-(∫ q in (0:ℝ)..y, f q)|≤_
  rw [hE]
  refine hint.trans ((mul_le_mul_of_nonneg_left hclose (by positivity : 0≤W+2*correctionH t*U)).trans ?_)
  have hsU : s*U=s+5*Real.pi^2/2 := by
    dsimp only [U]
    field_simp [hs.1.ne']
    ring
  have h₁ := mul_le_mul_of_nonneg_right hs.2 hnonW
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right hs.2 (5*Real.pi^2/2))
    (show 0≤2*correctionH t by positivity)
  calc
    _ = η*(s*W+(2*correctionH t)*(s*U)) := by ring
    _ ≤ _ := by rw [hsU]; exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hη

theorem residual_profile_bound {G H : ℝ → ℝ} {d t Y η : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d∈Icc 0 Real.pi) (ht : 0≤t) (htY : t≤Y)
    (hG0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hH0 : ∀ s∈Ioc 0 Real.pi, 0≤H s)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGc : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (hHc : ∀ s∈Ioc 0 Real.pi, H s≤5*s)
    (hη : 0≤η) (hclose : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s) :
    |unnormalizedResidual H d t-unnormalizedResidual G d t| ≤
      (1/(4*Real.pi))*η*(Real.pi*uniformWEnvelope Y+
        Real.pi*(2*correctionH t*(Real.pi+5*Real.pi^2/2))) := by
  let J := fun s => innerResidual d s (H s) t-innerResidual d s (G s) t
  let C := 2*correctionH t*(Real.pi+5*Real.pi^2/2)
  let B := fun s => η*(Real.pi*kernelWEnvelope d t Y s+C)
  have hY : 0≤Y := ht.trans htY
  have hGi : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume 0 Real.pi :=
    (corrected_subgraph_fubini hG hd.1 hd.2 ht hY hG0 hGY).1
  have hHi : IntervalIntegrable (fun s => innerResidual d s (H s) t) volume 0 Real.pi :=
    (corrected_subgraph_fubini hH hd.1 hd.2 ht hY hH0 hHY).1
  have hJi : IntervalIntegrable J volume 0 Real.pi := hHi.sub hGi
  have hWi := (kernelWEnvelope_intervalIntegrable d t Y).const_mul Real.pi
  have hCi : IntervalIntegrable (fun _ : ℝ => C) volume 0 Real.pi := continuous_const.intervalIntegrable _ _
  have hBi : IntervalIntegrable B volume 0 Real.pi := (hWi.add hCi).const_mul η
  have hbound : (∫ s in (0:ℝ)..Real.pi, |J s|) ≤∫ s in (0:ℝ)..Real.pi, B s := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_mono_ae hJi.abs.1 hBi.1
    let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
    have hAE := ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) Real.pi) measurableSet_Ioc
    have hne (a : ℝ) : ∀ᵐ s ∂μ, s≠a := ae_restrict_of_ae (by
      rw [ae_iff]
      simpa only [not_ne_iff,setOf_eq_eq_singleton] using measure_singleton a)
    filter_upwards [hAE,hne d,hne (2*Real.pi-d)] with s hs hm hp
    exact residual_inner_profile_bound hd hs ht hm hp (hG0 s hs) (hH0 s hs) (hGY s hs) (hHY s hs)
      (hGc s hs) (hHc s hs) hη (hclose s hs)
  have hB' : (∫ s in (0:ℝ)..Real.pi, B s) ≤ η*(Real.pi*uniformWEnvelope Y+Real.pi*C) := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hWi hCi,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (kernelWEnvelope_integral_uniform hd ht htY) Real.pi_pos.le) _) hη
  unfold unnormalizedResidual
  change |(1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, innerResidual d s (H s) t)-
    (1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, innerResidual d s (G s) t)|≤_
  rw [←mul_sub,←intervalIntegral.integral_sub hHi hGi,abs_mul,abs_of_pos (by positivity : 0<1/(4*Real.pi))]
  exact (mul_le_mul_of_nonneg_left (((intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans hbound).trans hB')
    (by positivity)).trans_eq (by dsimp only [C]; ring)

#print axioms residual_inner_profile_bound
#print axioms residual_profile_bound
end VortexM2
