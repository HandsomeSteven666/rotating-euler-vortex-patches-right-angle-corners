import VortexM2.RootError

/-! The endpoint model has Bernstein radius 3/2. Use the smaller closed
annulus here. The trace panels use the radius-two theorems. -/
namespace VortexM2.MellinEllipse
open RootGrid
open Set MeasureTheory Complex Metric
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

def unitAnnulus : Set ℂ := closedBall 0 (3/2) \ ball 0 (2/3)

theorem unitAnnulus_mem_of_norm {z : ℂ} (h₁ : (2/3:ℝ)≤‖z‖) (h₂ : ‖z‖≤3/2) :
    z∈unitAnnulus := by
  constructor
  · simpa only [Metric.mem_closedBall,dist_zero_right] using h₂
  · simpa only [Metric.mem_ball,dist_zero_right,not_lt] using h₁

theorem annularCoeff_geometric {H : ℂ→ℂ} {M : ℝ}
    (hH : AnalyticOnNhd ℂ H unitAnnulus) (hM : ∀ z∈unitAnnulus, ‖H z‖≤M)
    (k : ℤ) : ‖annularCoeff H 1 k‖ ≤ M*(2/3:ℝ)^k.natAbs := by
  have outer : AnalyticOnNhd ℂ H (closedBall 0 (3/2) \ ball 0 1) := by
    intro z hz
    exact hH z ⟨hz.1,fun h => hz.2 (ball_subset_ball (by norm_num : (2/3:ℝ)≤1) h)⟩
  have inner : AnalyticOnNhd ℂ H (closedBall 0 1 \ ball 0 (2/3)) := by
    intro z hz
    exact hH z ⟨closedBall_subset_closedBall (by norm_num : (1:ℝ)≤3/2) hz.1,hz.2⟩
  cases k with
  | ofNat n =>
    rw [← annularCoeff_radius_eq (by norm_num : (0:ℝ)<1) (by norm_num) outer]
    have h := annularCoeff_norm_bound (H:=H) (M:=M) (by norm_num : (0:ℝ)<3/2)
      (fun z hz => by
        have hh : ‖z‖=3/2 := by simpa only [mem_sphere,dist_zero_right] using hz
        exact hM z (unitAnnulus_mem_of_norm (by rw [hh]; norm_num) hh.le)) (n:ℤ)
    rw [zpow_neg,zpow_natCast,← inv_pow,show ((3/2:ℝ)⁻¹) = 2/3 by norm_num] at h
    simpa using h
  | negSucc n =>
    rw [annularCoeff_radius_eq (by norm_num : (0:ℝ)<2/3) (by norm_num) inner]
    have h := annularCoeff_norm_bound (H:=H) (M:=M) (by norm_num : (0:ℝ)<2/3)
      (fun z hz => by
        have hh : ‖z‖=2/3 := by simpa only [mem_sphere,dist_zero_right] using hz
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
  have hs : Summable (fun k : ℤ => M*(2/3:ℝ)^k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).mul_left M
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


section
open Finset
theorem chebRealCoeff_bound {F : ℂ→ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M) (n : ℕ) :
    |chebRealCoeff F n|≤M*(2/3:ℝ)^n :=
  (Complex.abs_re_le_norm _).trans (by simpa using annularCoeff_geometric ha hM (n:ℤ))

theorem joukowski_cheb_real_series {F : ℂ→ℂ} {M x : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M)
    (hx : x∈Icc (-1:ℝ) 1) :
    (F (x:ℂ)).re = chebRealCoeff F 0 +
      ∑' n : ℕ, 2*chebRealCoeff F (n+1)*chebEval (n+1) x := by
  let H := joukowskiPull F
  let θ := Real.arccos x
  let w := circleMap 0 1 θ
  let a := fun k : ℤ => annularCoeff H 1 k*w^k
  have hw' : (w+w⁻¹)/2 = (x:ℂ) := by
    have hh := circleMap_unit_pow_add_inv 1 θ
    simp only [Nat.cast_one,zpow_one,zpow_neg_one,chebEval] at hh
    rw [show Real.cos θ=x from Real.cos_arccos hx.1 hx.2] at hh
    change w+w⁻¹=2*(x:ℂ) at hh
    rw [hh]
    ring
  have hsum := unitCircle_laurent_expansion ha hM θ
  change HasSum a (H w) at hsum
  have Heven (v : ℂ) (_ : v≠0) : H v⁻¹=H v := by
    unfold H joukowskiPull
    rw [inv_inv,add_comm]
  have hpair (n : ℕ) : a ((n+1:ℕ):ℤ)+a (Int.negSucc n) =
      2*annularCoeff H 1 ((n+1:ℕ):ℤ)*(chebEval (n+1) x:ℂ) := by
    dsimp only [a]
    rw [show Int.negSucc n=-((n+1:ℕ):ℤ) by omega,annularCoeff_even Heven,←mul_add]
    have hh := circleMap_unit_pow_add_inv (n+1) θ
    rw [show Real.cos θ=x from Real.cos_arccos hx.1 hx.2] at hh
    change w^((n+1:ℕ):ℤ)+w^(-((n+1:ℕ):ℤ))=2*(chebEval (n+1) x:ℂ) at hh
    rw [hh]
    ring
  have hh := hsum.tsum_eq
  rw [laurent_paired_sum hsum.summable] at hh
  simp_rw [hpair] at hh
  change _ = F ((w+w⁻¹)/2) at hh
  rw [hw'] at hh
  have hnat : Summable (fun n : ℕ => 2*annularCoeff H 1 ((n+1:ℕ):ℤ)*(chebEval (n+1) x:ℂ)) := by
    apply Summable.of_norm
    have hm : 0≤M := (norm_nonneg _).trans
      (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
    have hgeom : Summable (fun n : ℕ => (2*M)*(2/3:ℝ)^(n+1)) := by
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).mul_left (2*M*(2/3))
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgeom
    intro n
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    have h1 := chebEval_abs_le_one (n+1) hx.1 hx.2
    have h2 := annularCoeff_geometric ha hM ((n+1:ℕ):ℤ)
    have h3 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity : 0≤M*(2/3:ℝ)^(n+1))
    have h4 : ‖annularCoeff H 1 ((n+1:ℕ):ℤ)‖*|chebEval (n+1) x| ≤ M*(2/3:ℝ)^(n+1) := by
      simpa using h3
    linarith only [h4]
  have hr := congrArg Complex.re hh.symm
  rw [Complex.add_re] at hr
  have hsumRe := Complex.reCLM.map_tsum hnat
  simp only [Complex.reCLM_apply] at hsumRe
  rw [hsumRe] at hr
  simp [a,H,chebRealCoeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at hr
  exact hr

theorem analytic_series {F : ℂ → ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z ∈ unitAnnulus, ‖joukowskiPull F z‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasSum (fun m => modes F m * chebEval m x) (F (x:ℂ)).re := by
  let b := fun k : ℕ => 2 * chebRealCoeff F (k+1) * chebEval (k+1) x
  have hm : 0 ≤ M := (norm_nonneg _).trans
    (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
  have hg : Summable (fun k : ℕ => 2*M*(2/3:ℝ)^(k+1)) := by
    simpa only [pow_succ,mul_assoc,mul_comm (2/3:ℝ)] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_left
        (2*M*(2/3))
  have hb : Summable b := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hg
    intro k
    unfold b
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (chebRealCoeff_bound ha hM (k+1))
      (chebEval_abs_le_one (k+1) hx.1 hx.2) (abs_nonneg _) (by positivity)
    linarith only [h]
  have hi := (hasSum_nat_add_iff (f := fun m => modes F m * chebEval m x) 1).mp hb.hasSum
  rw [joukowski_cheb_real_series ha hM hx]
  simp only [Finset.sum_range_one,modes,chebEval,mul_one] at hi
  rw [add_comm]
  exact hi


theorem endpoint_error {F : ℂ → ℂ} {x : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z ∈ unitAnnulus, ‖joukowskiPull F z‖ ≤ 1000000)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |(F (x:ℂ)).re - interp 128 (fun y => (F (y:ℂ)).re) x| ≤ 1/10^15 := by
  have h := series_error (n := 128) (M := 1000000) (f := fun y => (F (y:ℂ)).re)
    (by decide) hx (analytic_series ha hM) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have hb : ∀ k ≥ 128, |modes F k| ≤ 2*1000000*(2/3)^k := by
    rintro (_|k) hk
    · omega
    · rw [modes,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (chebRealCoeff_bound ha hM _) (by norm_num)
  exact (h hb).trans (by norm_num)

#print axioms endpoint_error
end
end VortexM2.MellinEllipse
