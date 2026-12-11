import VortexM2.MultiplierLeading
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem truncated_log_bound {f : ℝ → ℝ} {u v ε : ℝ}
    (hu : 0<u) (huv : u≤v) (hf : ContinuousOn f (Icc u v))
    (hc : ∀ s ∈ Icc u v, |s*f s-1|≤ε) :
    |(∫ s in u..v, f s)-Real.log (v/u)| ≤ ε*Real.log (v/u) := by
  have hv : 0<v := hu.trans_le huv
  have hi : IntervalIntegrable f volume u v :=
    (uIcc_of_le huv ▸ hf : ContinuousOn f (uIcc u v)).intervalIntegrable
  have hInv : ContinuousOn (fun s : ℝ => s⁻¹) (Icc u v) :=
    continuousOn_id.inv₀ (fun s hs => ne_of_gt (hu.trans_le hs.1))
  have hLp (r : ℝ) : IntervalIntegrable (fun s : ℝ => r*s⁻¹) volume u v :=
    (uIcc_of_le huv ▸ continuousOn_const.mul hInv :
       ContinuousOn (fun s : ℝ => r*s⁻¹) (uIcc u v)).intervalIntegrable
  have hlow : (∫ s in u..v, (1-ε)*s⁻¹) ≤ ∫ s in u..v, f s :=
    intervalIntegral.integral_mono_on huv (hLp _) hi (fun s hs => by
      have hp : 0<s := hu.trans_le hs.1
      have hh := (abs_le.mp (hc s hs)).1
      rw [← div_eq_mul_inv, div_le_iff₀ hp]
      linarith)
  have hhigh : (∫ s in u..v, f s) ≤ ∫ s in u..v, (1+ε)*s⁻¹ :=
    intervalIntegral.integral_mono_on huv hi (hLp _) (fun s hs => by
      have hp : 0<s := hu.trans_le hs.1
      have hh := (abs_le.mp (hc s hs)).2
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      linarith)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu hv] at hlow hhigh
  apply abs_le.mpr
  constructor <;> linarith

theorem truncated_log_average {f : ℝ → ℝ} {b : ℝ} (hb : 0<b)
    (hf : ContinuousOn f (Ioc 0 b))
    (h : Tendsto (fun s => s*f s) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun u => (∫ s in u..b, f s)/(-Real.log u)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp h (ε/2) (by positivity)
  obtain ⟨U,hU,hUd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  let v := min (b/2) (min (r/2) (1/2))
  have hv : 0<v := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hvb : v≤b := (min_le_left _ _).trans (by linarith)
  have hvr : v<r := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hv1 : v<1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let C := (∫ s in v..b, f s) + Real.log v
  have hC : ∀ᶠ u in 𝓝[>] (0:ℝ), Real.log u < -(2*|C|/ε) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds, hC]
    with u hu huv hcu
  have hu0 : 0<u := hu
  have hL : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 (huv.trans hv1))
  have hc : ∀ s ∈ Icc u v, |s*f s-1|≤ ε/2 := by
    intro s hs
    have hsp : 0<s := hu0.trans_le hs.1
    have hsU : s∈U := hrU (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hsp] using hs.2.trans_lt hvr)
    exact le_of_lt (by simpa [Real.dist_eq] using hUd ⟨hsU,hsp⟩)
  have hfuv : ContinuousOn f (Icc u v) := hf.mono (fun s hs => ⟨hu0.trans_le hs.1,hs.2.trans hvb⟩)
  have hfvb : ContinuousOn f (Icc v b) := hf.mono (fun s hs => ⟨hv.trans_le hs.1,hs.2⟩)
  have hbnd := truncated_log_bound hu0 huv.le hfuv hc
  have hj := intervalIntegral.integral_add_adjacent_intervals
    ((uIcc_of_le huv.le ▸ hfuv : ContinuousOn f (uIcc u v)).intervalIntegrable (μ:=volume))
    ((uIcc_of_le hvb ▸ hfvb : ContinuousOn f (uIcc v b)).intervalIntegrable (μ:=volume))
  rw [Real.log_div hv.ne' hu0.ne'] at hbnd
  rw [Real.dist_eq, div_sub_one hL.ne', abs_div, abs_of_pos hL, div_lt_iff₀ hL]
  have decomp : (∫ s in u..b, f s) - (-Real.log u) =
      ((∫ s in u..v, f s)-(Real.log v-Real.log u))+C := by dsimp [C]; rw [←hj]; ring
  rw [decomp]
  have hCsmall : |C| < (ε/2)*(-Real.log u) := by
    have htt : 2*|C|/ε < -Real.log u := by linarith
    have hmul := (div_lt_iff₀ hε).mp htt
    linarith
  calc
    _ ≤ |(∫ s in u..v, f s)-(Real.log v-Real.log u)|+|C| := abs_add_le _ _
    _ ≤ (ε/2)*(Real.log v-Real.log u)+|C| := add_le_add_right hbnd _
    _ ≤ (ε/2)*(-Real.log u)+|C| := by
      gcongr
      linarith [Real.log_neg hv hv1]
    _ < ε * -Real.log u := by linarith

theorem truncated_log_average_endpoint {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 Real.pi))
    (h : Tendsto (fun s => s*f s) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d => (∫ s in (4*d)..Real.pi, f s)/endpointWeight d)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h4 : Tendsto (fun d : ℝ => 4*d) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hd.const_mul 4,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact mul_pos (by norm_num) (show 0<d from hd)
  have hmain := (truncated_log_average Real.pi_pos hf h).comp h4
  have hi := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
  have hn := h1.add (hi.const_mul (Real.log 4))
  have hb := h1.sub (hi.const_mul (1+Real.log Real.pi))
  have hnorm := hn.div hb (by simp)
  simp only [mul_zero, add_zero, sub_zero, div_one] at hnorm
  have hratio : Tendsto (fun d => (-Real.log (4*d))/endpointWeight d)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with d hdp hds
    have hp : 0<d := hdp
    have hl : Real.log d≠0 := (Real.log_neg hp (by linarith)).ne
    have hw : 0 < endpointWeight d := by
      have hbig : 1< Real.pi/d := (lt_div_iff₀ hp).mpr (by linarith [Real.pi_gt_three])
      unfold endpointWeight
      linarith [Real.log_pos hbig]
    have hident : (1-(1+Real.log Real.pi)*(Real.log d)⁻¹) =
        -endpointWeight d/Real.log d := by
      rw [endpointWeight,Real.log_div Real.pi_pos.ne' hp.ne']
      field_simp [hl]
      ring
    change (1+Real.log 4*(Real.log d)⁻¹)/(1-(1+Real.log Real.pi)*(Real.log d)⁻¹) = _
    rw [hident, Real.log_mul (by norm_num : (4:ℝ)≠0) hp.ne']
    field_simp [hl,hw.ne']
    ring
  have hm := hmain.mul hratio
  simp only [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with d hdp hds
  have hz : -Real.log (4*d)≠0 :=
    (neg_pos.mpr (Real.log_neg (mul_pos (by norm_num) (show 0<d from hdp)) (by linarith))).ne'
  simp only [Function.comp_apply]
  by_cases hw : endpointWeight d = 0
  · simp [hw]
  · have hlog : Real.log (4*d) ≠ 0 := fun h => hz (by simp [h])
    field_simp [hz, hw, hlog]

theorem weighted_kernelU_continuousOn {G : ℝ → ℝ}
    (hc : ContinuousOn G (Ioc 0 Real.pi)) :
    ContinuousOn (fun s => Real.exp (-(G s))*kernelU s (G s)) (Ioc 0 Real.pi) := by
  have hN : ContinuousOn (fun s => kernelN s (G s)) (Ioc 0 Real.pi) := by
    unfold kernelN
    exact (Real.continuous_cosh.comp_continuousOn hc).sub Real.continuous_cos.continuousOn
  have hp : ∀ s ∈ Ioc 0 Real.pi, kernelN s (G s) ≠ 0 := by
    intro s hs
    apply ne_of_gt
    exact (show 0<2/Real.pi^2*s^2 by have := hs.1; positivity).trans_le
      (kernelN_angular_minorant (y:=G s) (by simpa [abs_of_pos hs.1] using hs.2))
  unfold kernelU
  exact (Real.continuous_exp.comp_continuousOn hc.neg).mul
    (continuousOn_const.add ((Real.continuous_sinh.comp_continuousOn hc).div hN hp))

theorem kernelU_log_average {G : ℝ → ℝ}
    (hG : Tendsto (fun s => G s/s) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hc : ContinuousOn G (Ioc 0 Real.pi)) :
    Tendsto (fun d => (∫ s in (4*d)..Real.pi, Real.exp (-(G s))*kernelU s (G s))
      / endpointWeight d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  exact truncated_log_average_endpoint (weighted_kernelU_continuousOn hc) (kernelU_endpoint_leading hG)

#print axioms truncated_log_bound
#print axioms truncated_log_average
#print axioms truncated_log_average_endpoint
#print axioms kernelU_log_average
end VortexM2
