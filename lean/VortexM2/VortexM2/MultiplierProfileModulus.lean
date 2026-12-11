import VortexM2.ResidualProfileModulus
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def truncatedKernelU (G : ℝ → ℝ) (d : ℝ) : ℝ :=
  ∫ s in (4*d)..Real.pi, Real.exp (-(G s))*kernelU s (G s)

theorem truncatedKernelU_profile_bound {G H : ℝ → ℝ} {d η : ℝ}
    (hd : 0<d) (hdπ : 5*d≤Real.pi)
    (hG : ContinuousOn G (Ioc 0 Real.pi)) (hH : ContinuousOn H (Ioc 0 Real.pi))
    (hGc : ∀ s∈Ioc 0 Real.pi, G s∈Icc 0 (5*s))
    (hHc : ∀ s∈Ioc 0 Real.pi, H s∈Icc 0 (5*s))
    (hrel : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s) :
    |truncatedKernelU H d-truncatedKernelU G d| ≤
      coneWeightedUCap*η*Real.log (Real.pi/(4*d)) := by
  have h4 : 4*d≤Real.pi := by linarith
  have h4p : 0<4*d := by positivity
  let U := fun (G : ℝ → ℝ) s => Real.exp (-(G s))*kernelU s (G s)
  have hUi (G : ℝ → ℝ) (hc : ContinuousOn G (Ioc 0 Real.pi)) :
      IntervalIntegrable (U G) volume (4*d) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h4]
    exact (weighted_kernelU_continuousOn hc).mono (fun s hs => ⟨h4p.trans_le hs.1,hs.2⟩)
  have hInv : IntervalIntegrable (fun s : ℝ => (coneWeightedUCap*η)*s⁻¹) volume (4*d) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h4]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun s hs => (h4p.trans_le hs.1).ne'))
  change |(∫ s in (4*d)..Real.pi, U H s)-(∫ s in (4*d)..Real.pi, U G s)|≤_
  rw [←intervalIntegral.integral_sub (hUi H hH) (hUi G hG)]
  refine (intervalIntegral.abs_integral_le_integral_abs h4).trans ?_
  refine (intervalIntegral.integral_mono_on h4 ((hUi H hH).sub (hUi G hG)).abs hInv ?_).trans_eq ?_
  · intro s hs
    have hs' : s∈Ioc 0 Real.pi := ⟨h4p.trans_le hs.1,hs.2⟩
    have h := cone_weightedU_relative hs'.1 hs'.2 (hGc s hs') (hHc s hs') (hrel s hs')
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hs'.1).mpr
    exact (mul_comm _ _).le.trans h
  · rw [intervalIntegral.integral_const_mul,integral_inv_of_pos h4p Real.pi_pos]

theorem truncatedKernelU_abs_bound {G : ℝ → ℝ} {d : ℝ}
    (hd : 0<d) (hdπ : 5*d≤Real.pi) (hG : ContinuousOn G (Ioc 0 Real.pi))
    (hGc : ∀ s∈Ioc 0 Real.pi, G s∈Icc 0 (5*s)) :
    |truncatedKernelU G d|≤(Real.pi+5*Real.pi^2/2)*Real.log (Real.pi/(4*d)) := by
  have h4 : 4*d≤Real.pi := by linarith
  have h4p : 0<4*d := by positivity
  let U := fun s => Real.exp (-(G s))*kernelU s (G s)
  let C := Real.pi+5*Real.pi^2/2
  have hUi : IntervalIntegrable U volume (4*d) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h4]
    exact (weighted_kernelU_continuousOn hG).mono (fun s hs => ⟨h4p.trans_le hs.1,hs.2⟩)
  have hInv : IntervalIntegrable (fun s : ℝ => C*s⁻¹) volume (4*d) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h4]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun s hs => (h4p.trans_le hs.1).ne'))
  change |(∫ s in (4*d)..Real.pi, U s)|≤_
  refine (intervalIntegral.abs_integral_le_integral_abs h4).trans ?_
  refine (intervalIntegral.integral_mono_on h4 hUi.abs hInv ?_).trans_eq ?_
  · intro s hs
    have hs' : s∈Ioc 0 Real.pi := ⟨h4p.trans_le hs.1,hs.2⟩
    have h0 := hGc s hs'
    have hN : 0 < kernelN s (G s) := (show 0<2/Real.pi^2*s^2 by have := hs'.1; positivity).trans_le
      (kernelN_angular_minorant (y:=G s) (by simpa [abs_of_pos hs'.1] using hs'.2))
    have hU : 0≤U s := mul_nonneg (Real.exp_pos _).le
      (add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr h0.1) hN.le))
    rw [abs_of_nonneg hU,←div_eq_mul_inv]
    refine (angular_integrand_conic_majorant hs'.1 hs'.2 h0.1 h0.2).trans ?_
    apply (le_div_iff₀ hs'.1).mpr
    rw [show (1+Real.pi^2*5/(2*s))*s=s+5*Real.pi^2/2 by field_simp [hs'.1.ne']; ring]
    exact add_le_add_right hs'.2 _
  · rw [intervalIntegral.integral_const_mul,integral_inv_of_pos h4p Real.pi_pos]

theorem normalizedMultiplier_profiles_near {G H : ℝ → ℝ} {Y d η : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hGc : ContinuousOn G (Ioc 0 Real.pi)) (hHc : ContinuousOn H (Ioc 0 Real.pi))
    (hd : 0<d) (hdπ : 5*d≤Real.pi) (hη : 0≤η)
    (hGd : G d≤2*d) (hHd : H d≤2*d)
    (hGY : ∀ s∈Ioc 0 Real.pi, G s≤Y) (hHY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hGcone : ∀ s∈Ioc 0 Real.pi, G s∈Icc 0 (5*s))
    (hHcone : ∀ s∈Ioc 0 Real.pi, H s∈Icc 0 (5*s))
    (hrel : ∀ s∈Ioc 0 Real.pi, |H s-G s|≤η*s) :
    |boundaryMultiplier H d (H d)/(d*endpointWeight d)-
      boundaryMultiplier G d (G d)/(d*endpointWeight d)| ≤
      (1/(4*Real.pi))*(2*multiplierErrorCap/(endpointWeight d)+
        2*(2*coneWeightedUCap+(Real.pi+5*Real.pi^2/2))*η) := by
  let L := endpointWeight d
  let I := fun K => truncatedKernelU K d
  let W := fun (K : ℝ → ℝ) => ∫ s in (0:ℝ)..Real.pi, Real.exp (-(K s))*kernelW d (K d) s (K s)
  let E := fun K => W K-2*K d*I K
  let C := Real.pi+5*Real.pi^2/2
  have hs : d∈Ioc 0 Real.pi := ⟨hd,by linarith [Real.pi_pos]⟩
  have hL₁ := endpointWeight_ge_one (⟨d,hd.le,hs.2⟩ : PhaseInterval) hd
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hlog : Real.log (Real.pi/(4*d))≤L := by
    have hu : Real.pi/(4*d)≤Real.pi/d := div_le_div_of_nonneg_left Real.pi_pos.le hd (by linarith)
    have hh := Real.log_le_log (div_pos Real.pi_pos (show 0<4*d by positivity)) hu
    dsimp only [L,endpointWeight]
    linarith
  have hEG : |E G|≤d*multiplierErrorCap :=
    multiplier_remainder hG hGc hd hdπ (hGcone d hs).1 hGd
      (fun s hs => (hGcone s hs).1) hGY (fun s hs => (hGcone s hs).2)
  have hEH : |E H|≤d*multiplierErrorCap :=
    multiplier_remainder hH hHc hd hdπ (hHcone d hs).1 hHd
      (fun s hs => (hHcone s hs).1) hHY (fun s hs => (hHcone s hs).2)
  have hE : |(E H-E G)/(d*L)|≤2*multiplierErrorCap/L := by
    rw [abs_div,abs_of_pos (mul_pos hd hL)]
    apply (div_le_iff₀ (mul_pos hd hL)).mpr
    have hh := (abs_sub (E H) (E G)).trans (add_le_add hEH hEG)
    refine hh.trans_eq ?_
    field_simp [hL.ne']
    ring
  have hI : |(I H-I G)/L|≤coneWeightedUCap*η := by
    rw [abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    refine (truncatedKernelU_profile_bound hd hdπ hGc hHc hGcone hHcone hrel).trans ?_
    exact mul_le_mul_of_nonneg_left hlog (by unfold coneWeightedUCap kernelUyCap; positivity)
  have hIG : |I G/L|≤C := by
    rw [abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    refine (truncatedKernelU_abs_bound hd hdπ hGc hGcone).trans ?_
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hDH : |H d/d|≤2 := by
    rw [abs_of_nonneg (div_nonneg (hHcone d hs).1 hd.le)]
    exact (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hHd)
  have hΔ : |(H d-G d)/d|≤η := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (hrel d hs)
  have hP : |(H d/d)*((I H-I G)/L)+((H d-G d)/d)*(I G/L)|≤
      (2*coneWeightedUCap+C)*η := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul hDH hI (abs_nonneg _) (show (0:ℝ)≤2 by norm_num)
    have h₂ := mul_le_mul hΔ hIG (abs_nonneg _) hη
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hEq : boundaryMultiplier H d (H d)/(d*L)-boundaryMultiplier G d (G d)/(d*L) =
      (1/(4*Real.pi))*((E H-E G)/(d*L)+2*((H d/d)*((I H-I G)/L)+((H d-G d)/d)*(I G/L))) := by
    unfold boundaryMultiplier
    change ((1/(4*Real.pi))*W H)/(d*L)-((1/(4*Real.pi))*W G)/(d*L)=_
    dsimp only [E]
    field_simp [hd.ne',hL.ne',Real.pi_ne_zero]
    ring
  change |boundaryMultiplier H d (H d)/(d*L)-boundaryMultiplier G d (G d)/(d*L)|≤_
  rw [hEq,abs_mul,abs_of_pos (by positivity : 0<1/(4*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (show 0≤1/(4*Real.pi) by positivity)
  refine (abs_add_le _ _).trans (add_le_add hE ?_)
  rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  exact (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [C]; ring)

#print axioms truncatedKernelU_profile_bound
#print axioms truncatedKernelU_abs_bound
#print axioms normalizedMultiplier_profiles_near
end VortexM2
