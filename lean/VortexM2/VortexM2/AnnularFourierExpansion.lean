import VortexM2.LaurentFourier

open Set MeasureTheory Complex Metric
open scoped Topology
namespace VortexM2

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

def unitAnnulus : Set ℂ := closedBall 0 2 \ ball 0 (1/2)

theorem unitAnnulus_mem_of_norm {z : ℂ} (h₁ : (1/2:ℝ)≤‖z‖) (h₂ : ‖z‖≤2) :
    z∈unitAnnulus := by
  constructor
  · simpa only [Metric.mem_closedBall,dist_zero_right] using h₂
  · simpa only [Metric.mem_ball,dist_zero_right,not_lt] using h₁

theorem annularCoeff_geometric {H : ℂ→ℂ} {M : ℝ}
    (hH : AnalyticOnNhd ℂ H unitAnnulus) (hM : ∀ z∈unitAnnulus, ‖H z‖≤M)
    (k : ℤ) : ‖annularCoeff H 1 k‖ ≤ M*(1/2:ℝ)^k.natAbs := by
  have outer : AnalyticOnNhd ℂ H (closedBall 0 2 \ ball 0 1) := by
    intro z hz
    exact hH z ⟨hz.1,fun h => hz.2 (ball_subset_ball (by norm_num : (1/2:ℝ)≤1) h)⟩
  have inner : AnalyticOnNhd ℂ H (closedBall 0 1 \ ball 0 (1/2)) := by
    intro z hz
    exact hH z ⟨closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) hz.1,hz.2⟩
  cases k with
  | ofNat n =>
    rw [← annularCoeff_radius_eq (by norm_num : (0:ℝ)<1) (by norm_num) outer]
    have h := annularCoeff_norm_bound (H:=H) (M:=M) (by norm_num : (0:ℝ)<2)
      (fun z hz => by
        have hh : ‖z‖=2 := by simpa only [mem_sphere,dist_zero_right] using hz
        exact hM z (unitAnnulus_mem_of_norm (by rw [hh]; norm_num) hh.le)) (n:ℤ)
    simpa [zpow_neg,zpow_natCast,one_div,inv_pow] using h
  | negSucc n =>
    rw [annularCoeff_radius_eq (by norm_num : (0:ℝ)<1/2) (by norm_num) inner]
    have h := annularCoeff_norm_bound (H:=H) (M:=M) (by norm_num : (0:ℝ)<1/2)
      (fun z hz => by
        have hh : ‖z‖=1/2 := by simpa only [mem_sphere,dist_zero_right] using hz
        exact hM z (unitAnnulus_mem_of_norm hh.ge (by rw [hh]; norm_num))) (Int.negSucc n)
    simpa using h

theorem unitCircleTrace_continuous {H : ℂ→ℂ}
    (hH : AnalyticOnNhd ℂ H unitAnnulus) : Continuous (unitCircleTrace H) := by
  rw [continuous_iff_continuousOn_univ]
  exact hH.continuousOn.comp (fourier 1).continuous.continuousOn (fun x _ => by
    have hn : ‖(@fourier (2*Real.pi) 1) x‖=1 := by simp [fourier_apply]
    exact unitAnnulus_mem_of_norm (by rw [hn]; norm_num) (by rw [hn]; norm_num))

theorem unitCircle_laurent_expansion {H : ℂ→ℂ} {M : ℝ}
    (hH : AnalyticOnNhd ℂ H unitAnnulus) (hM : ∀ z∈unitAnnulus, ‖H z‖≤M)
    (θ : ℝ) :
    HasSum (fun k : ℤ => annularCoeff H 1 k*(circleMap 0 1 θ)^k)
      (H (circleMap 0 1 θ)) := by
  let f : C(AddCircle (2*Real.pi),ℂ) := ⟨unitCircleTrace H,unitCircleTrace_continuous hH⟩
  have hs : Summable (fun k : ℤ => M*(1/2:ℝ)^k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left M
    exact ⟨by simpa using h,by simpa using h⟩
  have hsum : Summable (fourierCoeff f) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro k
    change ‖fourierCoeff (unitCircleTrace H) k‖ ≤ _
    rw [← annularCoeff_eq_fourierCoeff]
    exact annularCoeff_geometric hH hM k
  have he := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2*Real.pi))
  simpa only [f,ContinuousMap.coe_mk,← annularCoeff_eq_fourierCoeff,fourier_eq_circleMap_zpow,
    smul_eq_mul,unitCircleTrace,zpow_one] using he

#print axioms unitCircle_laurent_expansion
end VortexM2
