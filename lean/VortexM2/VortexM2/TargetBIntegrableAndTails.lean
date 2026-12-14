import VortexM2.FastBiasedTraceFused
import VortexM2.RatChebSlopeMidpoint
import VortexM2.ConcreteTraceRealSlope
import VortexM2.WideComplexCheb

open Set Finset MeasureTheory
namespace VortexM2

/-! ### Part 1: Global integrability and exact forcing identity for `realFullTrace` -/

private theorem log_kernelN_bound_Ioo {x y M : ℝ} (hx0 : x ≠ 0) (hxpi : |x| ≤ Real.pi)
    (hM : 0 ≤ M) (hy : |y| ≤ M) :
    |Real.log (kernelN x y)| ≤
      Real.log (Real.cosh M + 1) + |Real.log (2 / Real.pi ^ 2)| + 2 * |Real.log x| :=
  log_kernelN_abs_bound hx0 hxpi hM hy

private theorem initialNewtonProfile_range_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) Real.pi) :
    0 ≤ initialNewtonProfile s ∧ initialNewtonProfile s ≤ 16 := by
  have hg := newCenter_goodProfile 0 (by simp [radius])
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · have h0 : initialNewtonProfile 0 = 0 := by
      change clampedCandidate newCoefficients 0 +
        extendedPerturbation (weightedBanachEquiv (0 : WeightedBanach)) 0 = 0
      rw [show clampedCandidate newCoefficients 0 = newCenter 0 from
        clampedCandidate_matches newCoefficients (⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩ : PhaseInterval)]
      simp [newCenter, candidateProfile, centerA, extendedPerturbation, weightedBanachEquiv]
    rw [h0]
    exact ⟨le_rfl, by norm_num⟩
  · have h1 := hg.nonneg s ⟨hpos, hs.2⟩
    have h2 := hg.cap s ⟨hpos, hs.2⟩
    exact ⟨h1, by linarith [Real.pi_lt_d2]⟩

private theorem initial_profile_deriv_measurable :
    Measurable (deriv initialNewtonProfile) :=
  measurable_deriv initialNewtonProfile

private theorem realRegTrace_intervalIntegrable_Icc {d t p : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable (realRegTrace d t p) volume 0 Real.pi := by
  let M : ℝ := |t| + 16
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let C : ℝ := Real.log (Real.cosh M + 1) + |Real.log (2 / Real.pi ^ 2)|
  let C0 : ℝ := (22 + |p|) * (|t| + 2 * C)
  let C1 : ℝ := (22 + |p|) * 2
  have hdom : IntervalIntegrable
      (fun s => C0 + C1 * |Real.log s| + C1 * |Real.log (s - d)|) volume 0 Real.pi :=
    ((continuous_const.intervalIntegrable _ _).add
      ((by simpa using (log_shift_intervalIntegrable 0 0 Real.pi).abs.const_mul C1 :
        IntervalIntegrable (fun s => C1 * |Real.log s|) volume 0 Real.pi))).add
      ((log_shift_intervalIntegrable d 0 Real.pi).abs.const_mul C1)
  have hGcont : Continuous initialNewtonProfile := (newCenter_goodProfile 0 (by simp [radius])).continuous
  have hmeas : Measurable (fun s =>
      Real.exp (-initialNewtonProfile s) * (deriv initialNewtonProfile s - p) *
        (t + (Real.log (kernelN s (initialNewtonProfile s)) -
          Real.log (kernelDminus d t s (initialNewtonProfile s))))) := by
    have hNmeas : Measurable (fun s => kernelN s (initialNewtonProfile s)) :=
      (Real.continuous_cosh.comp hGcont).sub Real.continuous_cos |>.measurable
    have hDmmeas : Measurable (fun s => kernelDminus d t s (initialNewtonProfile s)) := by
      unfold kernelDminus
      exact ((Real.continuous_cosh.comp (continuous_const.sub hGcont)).sub
        (Real.continuous_cos.comp (continuous_id.sub continuous_const))).measurable
    exact (((Real.continuous_exp.comp hGcont.neg).measurable).mul
      (initial_profile_deriv_measurable.sub measurable_const)).mul
      (measurable_const.add ((Real.measurable_log.comp hNmeas).sub
        (Real.measurable_log.comp hDmmeas)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom ⊢
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)),
      s ∈ Ioo (0 : ℝ) Real.pi ∧ s ≠ d := by
    have h1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ Real.pi :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ d :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h1, h2] with s hs hpi hsd
    exact ⟨⟨hs.1, lt_of_le_of_ne hs.2 hpi⟩, hsd⟩
  have hEq : (fun s =>
      Real.exp (-initialNewtonProfile s) * (deriv initialNewtonProfile s - p) *
        (t + (Real.log (kernelN s (initialNewtonProfile s)) -
          Real.log (kernelDminus d t s (initialNewtonProfile s))))) =ᵐ[volume.restrict (Ioc (0 : ℝ) Real.pi)]
      realRegTrace d t p := by
    filter_upwards [hae] with s ⟨hs, hsd⟩
    have hN : 0 ≤ kernelN s (initialNewtonProfile s) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * s ^ 2)
        (kernelN_angular_minorant (by rw [abs_of_pos hs.1]; exact hs.2.le))
    have hDm : 0 ≤ kernelDminus d t s (initialNewtonProfile s) := by
      unfold kernelDminus
      exact le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (s - d) ^ 2)
        (kernelN_angular_minorant (abs_le.mpr ⟨by linarith [hs.1, hd.2], by linarith [hs.2, hd.1]⟩))
    exact (realRegTrace_eq_exp_log (d := d) (t := t) (p := p) hs hN hDm).symm
  refine (hdom.mono' hmeas.aestronglyMeasurable ?_).congr hEq
  filter_upwards [hae] with s ⟨hs, hsd⟩
  have hG := initialNewtonProfile_range_Icc ⟨hs.1.le, hs.2.le⟩
  have hexp : |Real.exp (-initialNewtonProfile s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hG.1])
  have hslope : |deriv initialNewtonProfile s - p| ≤ 22 + |p| := by
    calc |deriv initialNewtonProfile s - p|
        ≤ |deriv initialNewtonProfile s| + |p| := abs_sub _ _
      _ ≤ 22 + |p| := by linarith [initial_real_slope_bound hs]
  have hNlog : |Real.log (kernelN s (initialNewtonProfile s))| ≤ C + 2 * |Real.log s| := by
    apply log_kernelN_bound_Ioo hs.1.ne' (by rw [abs_of_pos hs.1]; exact hs.2.le) hM
    rw [abs_of_nonneg hG.1]; dsimp [M]; linarith [abs_nonneg t, hG.2]
  have hDmlog : |Real.log (kernelDminus d t s (initialNewtonProfile s))| ≤ C + 2 * |Real.log (s - d)| := by
    unfold kernelDminus
    apply log_kernelN_bound_Ioo (sub_ne_zero.mpr hsd)
      (abs_le.mpr ⟨by linarith [hs.1, hd.2], by linarith [hs.2, hd.1]⟩) hM
    calc |t - initialNewtonProfile s| ≤ |t| + |initialNewtonProfile s| := abs_sub _ _
      _ ≤ M := by rw [abs_of_nonneg hG.1]; dsimp [M]; linarith [hG.2]
  have hfac : |t + (Real.log (kernelN s (initialNewtonProfile s)) -
      Real.log (kernelDminus d t s (initialNewtonProfile s)))| ≤
      (|t| + 2 * C) + 2 * |Real.log s| + 2 * |Real.log (s - d)| := by
    have h1 := abs_add t (Real.log (kernelN s (initialNewtonProfile s)) -
      Real.log (kernelDminus d t s (initialNewtonProfile s)))
    have h2 := abs_sub (Real.log (kernelN s (initialNewtonProfile s)))
      (Real.log (kernelDminus d t s (initialNewtonProfile s)))
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hprod1 : |Real.exp (-initialNewtonProfile s)| * |deriv initialNewtonProfile s - p| ≤ 22 + |p| := by
    calc |Real.exp (-initialNewtonProfile s)| * |deriv initialNewtonProfile s - p|
        ≤ 1 * (22 + |p|) := mul_le_mul hexp hslope (abs_nonneg _) zero_le_one
      _ = 22 + |p| := one_mul _
  have hprod2 := mul_le_mul hprod1 hfac (abs_nonneg _) (by positivity : 0 ≤ 22 + |p|)
  dsimp [C0, C1]
  linarith

private theorem realReflectedTrace_intervalIntegrable_Icc {d t p : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable (realReflectedTrace d t p) volume 0 Real.pi := by
  let M : ℝ := |t| + 16
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let C : ℝ := Real.log (Real.cosh M + 1) + |Real.log (2 / Real.pi ^ 2)|
  let C0 : ℝ := (22 + |p|) * (|t| + 2 * C)
  let C1 : ℝ := (22 + |p|) * 2
  have hdom : IntervalIntegrable
      (fun s => C0 + C1 * |Real.log s| + C1 * |Real.log (s + d)| + C1 * |Real.log (s - (2 * Real.pi - d))|)
      volume 0 Real.pi := by
    have h0 : IntervalIntegrable (fun s => C1 * |Real.log s|) volume 0 Real.pi := by
      simpa using (log_shift_intervalIntegrable 0 0 Real.pi).abs.const_mul C1
    have h1 : IntervalIntegrable (fun s => C1 * |Real.log (s + d)|) volume 0 Real.pi := by
      simpa [sub_neg_eq_add] using (log_shift_intervalIntegrable (-d) 0 Real.pi).abs.const_mul C1
    have h2 : IntervalIntegrable (fun s => C1 * |Real.log (s - (2 * Real.pi - d))|) volume 0 Real.pi :=
      (log_shift_intervalIntegrable (2 * Real.pi - d) 0 Real.pi).abs.const_mul C1
    exact (((continuous_const.intervalIntegrable _ _).add h0).add h1).add h2
  have hGcont : Continuous initialNewtonProfile := (newCenter_goodProfile 0 (by simp [radius])).continuous
  have hmeas : Measurable (realReflectedTrace d t p) := by
    unfold realReflectedTrace
    have hNmeas : Measurable (fun s => kernelN s (initialNewtonProfile s)) :=
      (Real.continuous_cosh.comp hGcont).sub Real.continuous_cos |>.measurable
    have hDpmeas : Measurable (fun s => kernelDplus d t s (initialNewtonProfile s)) := by
      unfold kernelDplus
      exact ((Real.continuous_cosh.comp (continuous_const.sub hGcont)).sub
        (Real.continuous_cos.comp (continuous_id.add continuous_const))).measurable
    exact (((Real.continuous_exp.comp hGcont.neg).measurable).mul
      (initial_profile_deriv_measurable.add measurable_const)).mul
      (((Real.measurable_log.comp hDpmeas).sub (Real.measurable_log.comp hNmeas)).sub measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ Real.pi :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with s hs hpi
  have hs' : s ∈ Ioo (0 : ℝ) Real.pi := ⟨hs.1, lt_of_le_of_ne hs.2 hpi⟩
  have hG := initialNewtonProfile_range_Icc ⟨hs'.1.le, hs'.2.le⟩
  have hexp : |Real.exp (-initialNewtonProfile s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hG.1])
  have hslope : |deriv initialNewtonProfile s + p| ≤ 22 + |p| := by
    calc |deriv initialNewtonProfile s + p|
        ≤ |deriv initialNewtonProfile s| + |p| := abs_add _ _
      _ ≤ 22 + |p| := by linarith [initial_real_slope_bound hs']
  have hNlog : |Real.log (kernelN s (initialNewtonProfile s))| ≤ C + 2 * |Real.log s| := by
    apply log_kernelN_bound_Ioo hs'.1.ne' (by rw [abs_of_pos hs'.1]; exact hs'.2.le) hM
    rw [abs_of_nonneg hG.1]; dsimp [M]; linarith [abs_nonneg t, hG.2]
  have hDplog : |Real.log (kernelDplus d t s (initialNewtonProfile s))| ≤
      C + 2 * |Real.log (s + d)| + 2 * |Real.log (s - (2 * Real.pi - d))| := by
    have hty : |t - initialNewtonProfile s| ≤ M := by
      calc |t - initialNewtonProfile s| ≤ |t| + |initialNewtonProfile s| := abs_sub _ _
        _ ≤ M := by rw [abs_of_nonneg hG.1]; dsimp [M]; linarith [hG.2]
    by_cases hsd : s + d ≤ Real.pi
    · have hb : |Real.log (kernelDplus d t s (initialNewtonProfile s))| ≤ C + 2 * |Real.log (s + d)| := by
        unfold kernelDplus
        exact log_kernelN_bound_Ioo (by linarith [hs'.1, hd.1])
          (by rw [abs_of_pos (by linarith [hs'.1, hd.1])]; exact hsd) hM hty
      linarith [abs_nonneg (Real.log (s - (2 * Real.pi - d)))]
    · push_neg at hsd
      have hcos : Real.cos (s + d) = Real.cos (s - (2 * Real.pi - d)) := by
        have : s + d = (s - (2 * Real.pi - d)) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi]
      have hDpEq : kernelDplus d t s (initialNewtonProfile s) =
          kernelN (s - (2 * Real.pi - d)) (t - initialNewtonProfile s) := by
        unfold kernelDplus kernelN; rw [hcos]
      rw [hDpEq]
      have hneg : s - (2 * Real.pi - d) < 0 := by linarith [hs'.2, hd.2]
      have habs_le : |s - (2 * Real.pi - d)| ≤ Real.pi := by
        rw [abs_of_neg hneg]; linarith [hsd]
      have hb := log_kernelN_bound_Ioo hneg.ne habs_le hM hty
      dsimp [C]
      linarith [abs_nonneg (Real.log (s + d))]
  have hfac : |Real.log (kernelDplus d t s (initialNewtonProfile s)) -
      Real.log (kernelN s (initialNewtonProfile s)) - t| ≤
      (|t| + 2 * C) + 2 * |Real.log s| + 2 * |Real.log (s + d)| + 2 * |Real.log (s - (2 * Real.pi - d))| := by
    have h1 := abs_sub (Real.log (kernelDplus d t s (initialNewtonProfile s)) -
      Real.log (kernelN s (initialNewtonProfile s))) t
    have h2 := abs_sub (Real.log (kernelDplus d t s (initialNewtonProfile s)))
      (Real.log (kernelN s (initialNewtonProfile s)))
    linarith
  rw [Real.norm_eq_abs]
  unfold realReflectedTrace
  rw [abs_mul, abs_mul]
  have hprod1 : |Real.exp (-initialNewtonProfile s)| * |deriv initialNewtonProfile s + p| ≤ 22 + |p| := by
    calc |Real.exp (-initialNewtonProfile s)| * |deriv initialNewtonProfile s + p|
        ≤ 1 * (22 + |p|) := mul_le_mul hexp hslope (abs_nonneg _) zero_le_one
      _ = 22 + |p| := one_mul _
  have hprod2 := mul_le_mul hprod1 hfac (abs_nonneg _) (by positivity : 0 ≤ 22 + |p|)
  dsimp [C0, C1]
  linarith

theorem realFullTrace_intervalIntegrable {d t p : ℝ} (hd : d ∈ Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable (realFullTrace d t p) volume 0 Real.pi :=
  (realRegTrace_intervalIntegrable_Icc hd).add (realReflectedTrace_intervalIntegrable_Icc hd)

theorem realRegTrace_intervalIntegrable_sub {d t p a b : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) Real.pi) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (realRegTrace d t p) volume a b :=
  (realRegTrace_intervalIntegrable_Icc hd).mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc ha hb)

theorem realReflectedTrace_intervalIntegrable_sub {d t p a b : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) Real.pi) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (realReflectedTrace d t p) volume a b :=
  (realReflectedTrace_intervalIntegrable_Icc hd).mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc ha hb)

theorem realFullTrace_intervalIntegrable_sub {d t p a b : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) Real.pi) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (realFullTrace d t p) volume a b :=
  (realFullTrace_intervalIntegrable hd).mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc ha hb)

/-- Exact identity expressing `initialTraceForcing d` as `(1 / (4π)) * ∫_0^π realFullTrace`. -/
theorem initialTraceForcing_eq_full_integral {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) Real.pi) :
    let G := initialNewtonProfile
    let t := G d
    let p := deriv G d
    initialTraceForcing d =
      (1 / (4 * Real.pi)) * (∫ s in (0 : ℝ)..Real.pi, realFullTrace d t p s) := by
  intro G t p
  rw [initial_archive_forcing_formula hd]
  congr 1
  have h1 : IntervalIntegrable (fun s =>
      ((1 - s / Real.pi) * monoExpr newCoefficients (centerZ s)) *
        (Real.exp (-G s) * (Real.log (kernelDplus d t s (G s)) -
          Real.log (kernelDminus d t s (G s))))) volume 0 Real.pi := by
    have hreg := realRegTrace_intervalIntegrable_Icc (d := d) (t := t) (p := 0) hd
    have href := realReflectedTrace_intervalIntegrable_Icc (d := d) (t := t) (p := 0) hd
    have hsum := hreg.add href
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hsum ⊢
    refine hsum.congr ?_
    have hpi : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ Real.pi :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    have hsd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ d :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hpi, hsd] with s hs hspi hne
    have hs' : s ∈ Ioo (0 : ℝ) Real.pi := ⟨hs.1, lt_of_le_of_ne hs.2 hspi⟩
    have hN : 0 ≤ kernelN s (G s) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * s ^ 2)
        (kernelN_angular_minorant (by rw [abs_of_pos hs'.1]; exact hs'.2.le))
    have hDm : 0 ≤ kernelDminus d t s (G s) := by
      unfold kernelDminus
      exact le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (s - d) ^ 2)
        (kernelN_angular_minorant (abs_le.mpr ⟨by linarith [hs'.1, hd.2], by linarith [hs'.2, hd.1]⟩))
    have hreg0 := realRegTrace_eq_exp_log (d := d) (t := t) (p := 0) hs' hN hDm
    have hder := initial_profile_deriv_eq_mono hs'
    unfold realReflectedTrace
    rw [hreg0, ← hder]
    ring
  have h2 : IntervalIntegrable (fun s => p * (Real.exp (-G s) * kernelW d t s (G s))) volume 0 Real.pi := by
    have hreg := (realRegTrace_intervalIntegrable_Icc (d := d) (t := t) (p := p) hd).sub
      (realRegTrace_intervalIntegrable_Icc (d := d) (t := t) (p := 0) hd)
    have href := (realReflectedTrace_intervalIntegrable_Icc (d := d) (t := t) (p := p) hd).sub
      (realReflectedTrace_intervalIntegrable_Icc (d := d) (t := t) (p := 0) hd)
    have hcomb := (href.add hreg).neg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hcomb ⊢
    refine hcomb.congr ?_
    have hpi : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ Real.pi :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    have hsd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)), s ≠ d :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hpi, hsd] with s hs hspi hne
    have hs' : s ∈ Ioo (0 : ℝ) Real.pi := ⟨hs.1, lt_of_le_of_ne hs.2 hspi⟩
    have hN : 0 ≤ kernelN s (G s) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * s ^ 2)
        (kernelN_angular_minorant (by rw [abs_of_pos hs'.1]; exact hs'.2.le))
    have hDm : 0 ≤ kernelDminus d t s (G s) := by
      unfold kernelDminus
      exact le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (s - d) ^ 2)
        (kernelN_angular_minorant (abs_le.mpr ⟨by linarith [hs'.1, hd.2], by linarith [hs'.2, hd.1]⟩))
    have hregP := realRegTrace_eq_exp_log (d := d) (t := t) (p := p) hs' hN hDm
    have hreg0 := realRegTrace_eq_exp_log (d := d) (t := t) (p := 0) hs' hN hDm
    change -((realReflectedTrace d t p s - realReflectedTrace d t 0 s) +
      (realRegTrace d t p s - realRegTrace d t 0 s)) = _
    unfold realReflectedTrace kernelW
    rw [hregP, hreg0]
    ring
  rw [← intervalIntegral.integral_const_mul p, ← intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_congr_ae
  have hzero : ∀ᵐ (s : ℝ) ∂volume, s ≠ 0 := by rw [ae_iff]; simp
  have hpi : ∀ᵐ (s : ℝ) ∂volume, s ≠ Real.pi := by rw [ae_iff]; simp
  have hsd : ∀ᵐ (s : ℝ) ∂volume, s ≠ d := by rw [ae_iff]; simp
  filter_upwards [hzero, hpi, hsd] with s hs0 hspi hne hmem
  rw [uIoc_of_le Real.pi_pos.le] at hmem
  have hs' : s ∈ Ioo (0 : ℝ) Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 hspi⟩
  have hN : 0 ≤ kernelN s (G s) :=
    le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * s ^ 2)
      (kernelN_angular_minorant (by rw [abs_of_pos hs'.1]; exact hs'.2.le))
  have hDm : 0 ≤ kernelDminus d t s (G s) := by
    unfold kernelDminus
    exact le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (s - d) ^ 2)
      (kernelN_angular_minorant (abs_le.mpr ⟨by linarith [hs'.1, hd.2], by linarith [hs'.2, hd.1]⟩))
  exact (realFullTrace_eq_forcing_integrand hs' hN hDm).symm

/-! ### Part 2: Near-origin singular tail bound on `[0, 2^(-50)]` -/

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem five_le_exp_two : (5 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem log_upper_of_le_exp17 {x : ℝ} (hpos : 0 < x) (hle : x ≤ Real.cosh 16 + 1) :
    Real.log x ≤ 17 := by
  have hcosh : Real.cosh 16 + 1 ≤ Real.exp 17 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-16) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h17 : Real.exp 17 = Real.exp 16 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h16 : (2 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    nlinarith [Real.exp_pos 16]
  calc Real.log x ≤ Real.log (Real.exp 17) := Real.log_le_log hpos (hle.trans hcosh)
    _ = 17 := Real.log_exp 17

private theorem neg_log_integral_zero (a : ℝ) :
    ∫ s in (0 : ℝ)..a, (-Real.log s) = a * (1 - Real.log a) := by
  rw [intervalIntegral.integral_neg, integral_log]
  simp only [zero_mul, sub_zero]
  ring

theorem near_origin_fullTrace_bound {d : ℝ}
    (hd : d ∈ Icc (5 / 2 : ℝ) 3)
    (hp : |deriv initialNewtonProfile d| ≤ 1 / 4) :
    let G := initialNewtonProfile
    let t := G d
    let p := deriv G d
    let s0 : ℝ := (2 : ℝ) ^ (-50 : ℤ)
    |∫ s in (0 : ℝ)..s0, realFullTrace d t p s| ≤ 1 / 10 ^ 12 := by
  intro G t p s0
  have hs0_pos : 0 < (2 : ℝ) ^ (-50 : ℤ) := by positivity
  have hs0_le : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 100 := by norm_num
  have hd_oo : d ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hd.1], by linarith [hd.2, Real.pi_gt_d2]⟩
  have ht_rng : 0 ≤ t ∧ t ≤ 16 := initialNewtonProfile_range_Icc ⟨hd_oo.1.le, hd_oo.2.le⟩
  have hpi_coef : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hdom_int : IntervalIntegrable (fun s => (800 : ℝ) + (-Real.log s)) volume 0 s0 :=
    (continuous_const.intervalIntegrable _ _).add intervalIntegral.intervalIntegrable_log'.neg
  have hpt : ∀ s ∈ Ioc (0 : ℝ) s0,
      |realFullTrace d t p s| ≤ 800 + (-Real.log s) := by
    intro s hs
    have hs_le_100 : s ≤ 1 / 100 := hs.2.trans hs0_le
    have hs_oo : s ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨hs.1, by linarith [hs_le_100, Real.pi_gt_d2]⟩
    have hGs := initialNewtonProfile_range_Icc ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hexp : Real.exp (-G s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hGs.1])
    have hN_lo : (1 / 5 : ℝ) * s ^ 2 ≤ kernelN s (G s) := by
      have h1 := kernelN_angular_minorant (y := G s) (by rw [abs_of_pos hs.1]; exact hs_oo.2.le)
      nlinarith [sq_nonneg s]
    have hN_pos : 0 < kernelN s (G s) := lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hs.1)) hN_lo
    have hN_hi : kernelN s (G s) ≤ Real.cosh 16 + 1 := by
      unfold kernelN
      have hc : Real.cosh (G s) ≤ Real.cosh 16 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hGs.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; exact hGs.2)
      linarith [Real.neg_one_le_cos s]
    have hty : |t - G s| ≤ 16 := abs_le.mpr ⟨by linarith [ht_rng.1, hGs.2], by linarith [ht_rng.2, hGs.1]⟩
    have hDm_lo : (1 / 2 : ℝ) ≤ kernelDminus d t s (G s) := by
      unfold kernelDminus
      have h1 := kernelN_angular_minorant (s := s - d) (y := t - G s)
        (abs_le.mpr ⟨by linarith [hs.1, hd.2, Real.pi_gt_d2], by linarith [hs_le_100, hd.1, Real.pi_pos]⟩)
      unfold kernelN at h1
      have hsd2 : (4 : ℝ) ≤ (s - d) ^ 2 := by nlinarith [hs_le_100, hd.1]
      nlinarith
    have hDm_pos : 0 < kernelDminus d t s (G s) := lt_of_lt_of_le (by norm_num) hDm_lo
    have hDm_hi : kernelDminus d t s (G s) ≤ Real.cosh 16 + 1 := by
      unfold kernelDminus
      have hc : Real.cosh (t - G s) ≤ Real.cosh 16 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; exact hty)
      linarith [Real.neg_one_le_cos (s - d)]
    have hDp_lo : (1 / 2 : ℝ) ≤ kernelDplus d t s (G s) := by
      unfold kernelDplus
      have h1 := kernelN_angular_minorant (s := s + d) (y := t - G s)
        (abs_le.mpr ⟨by linarith [hs.1, hd.1, Real.pi_pos], by linarith [hs_le_100, hd.2, Real.pi_gt_d2]⟩)
      unfold kernelN at h1
      have hsd2 : (4 : ℝ) ≤ (s + d) ^ 2 := by nlinarith [hs.1, hd.1]
      nlinarith
    have hDp_pos : 0 < kernelDplus d t s (G s) := lt_of_lt_of_le (by norm_num) hDp_lo
    have hDp_hi : kernelDplus d t s (G s) ≤ Real.cosh 16 + 1 := by
      unfold kernelDplus
      have hc : Real.cosh (t - G s) ≤ Real.cosh 16 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; exact hty)
      linarith [Real.neg_one_le_cos (s + d)]
    have hlogDm : |Real.log (kernelDminus d t s (G s))| ≤ 17 := by
      rw [abs_le]
      have hlo : -17 ≤ Real.log (kernelDminus d t s (G s)) := by
        calc (-17 : ℝ) ≤ -Real.log 2 := by linarith [log_two_le_one]
          _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log (kernelDminus d t s (G s)) := Real.log_le_log (by norm_num) hDm_lo
      exact ⟨hlo, log_upper_of_le_exp17 hDm_pos hDm_hi⟩
    have hlogDp : |Real.log (kernelDplus d t s (G s))| ≤ 17 := by
      rw [abs_le]
      have hlo : -17 ≤ Real.log (kernelDplus d t s (G s)) := by
        calc (-17 : ℝ) ≤ -Real.log 2 := by linarith [log_two_le_one]
          _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log (kernelDplus d t s (G s)) := Real.log_le_log (by norm_num) hDp_lo
      exact ⟨hlo, log_upper_of_le_exp17 hDp_pos hDp_hi⟩
    have hlogN : |Real.log (kernelN s (G s))| ≤ 17 + 2 * (-Real.log s) := by
      have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs.1.le (by linarith [hs_le_100])
      rw [abs_le]
      constructor
      · have h5 : Real.log (1 / 5 : ℝ) ≥ -2 := by
          rw [one_div, Real.log_inv]
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 5) five_le_exp_two
          rw [Real.log_exp] at this
          linarith
        have hl := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 1 / 5) (sq_pos_of_pos hs.1)) hN_lo
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hs.1.ne'), Real.log_pow] at hl
        push_cast at hl
        linarith
      · linarith [log_upper_of_le_exp17 hN_pos hN_hi]
    have hEq := realFullTrace_eq_forcing_integrand hs_oo hN_pos.le hDm_pos.le
    rw [hEq, ← initial_profile_deriv_eq_mono hs_oo]
    have hW : |kernelW d t s (G s)| ≤ 134 + 4 * (-Real.log s) := by
      unfold kernelW
      have hEqW : 2 * t + 2 * Real.log (kernelN s (G s)) -
          Real.log (kernelDminus d t s (G s)) - Real.log (kernelDplus d t s (G s)) =
          -(Real.log (kernelDplus d t s (G s)) + Real.log (kernelDminus d t s (G s)) -
            2 * Real.log (kernelN s (G s)) - 2 * t) := by ring
      rw [hEqW, abs_neg]
      have h1 := abs_sub (Real.log (kernelDplus d t s (G s)) + Real.log (kernelDminus d t s (G s)) -
        2 * Real.log (kernelN s (G s))) (2 * t)
      have h2 := abs_sub (Real.log (kernelDplus d t s (G s)) + Real.log (kernelDminus d t s (G s)))
        (2 * Real.log (kernelN s (G s)))
      have h3 := abs_add (Real.log (kernelDplus d t s (G s))) (Real.log (kernelDminus d t s (G s)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht_rng.1] at h1
      linarith
    have hdiff : |Real.log (kernelDplus d t s (G s)) - Real.log (kernelDminus d t s (G s))| ≤ 34 := by
      linarith [abs_sub (Real.log (kernelDplus d t s (G s))) (Real.log (kernelDminus d t s (G s)))]
    have htri := abs_sub
      (deriv G s * (Real.exp (-G s) * (Real.log (kernelDplus d t s (G s)) - Real.log (kernelDminus d t s (G s)))))
      (p * (Real.exp (-G s) * kernelW d t s (G s)))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    have hterm1 : |deriv G s| * (Real.exp (-G s) * |Real.log (kernelDplus d t s (G s)) -
        Real.log (kernelDminus d t s (G s))|) ≤ 22 * 34 := by
      have ha : Real.exp (-G s) * |Real.log (kernelDplus d t s (G s)) -
          Real.log (kernelDminus d t s (G s))| ≤ 34 := by
        calc _ ≤ 1 * 34 := mul_le_mul hexp hdiff (abs_nonneg _) zero_le_one
          _ = 34 := one_mul _
      exact mul_le_mul (initial_real_slope_bound hs_oo) ha (by positivity) (by norm_num)
    have hterm2 : |p| * (Real.exp (-G s) * |kernelW d t s (G s)|) ≤
        (1 / 4) * (134 + 4 * (-Real.log s)) := by
      have ha : Real.exp (-G s) * |kernelW d t s (G s)| ≤ 134 + 4 * (-Real.log s) := by
        calc _ ≤ 1 * (134 + 4 * (-Real.log s)) := mul_le_mul hexp hW (abs_nonneg _) zero_le_one
          _ = 134 + 4 * (-Real.log s) := one_mul _
      exact mul_le_mul hp ha (by positivity) (by norm_num)
    have hlog_pos : 0 ≤ -Real.log s := by
      have := Real.log_nonpos hs.1.le (by linarith [hs_le_100])
      linarith
    linarith [htri, hterm1, hterm2, hlog_pos]
  have hs0_pi : s0 ≤ Real.pi := by exact hs0_le.trans (by linarith [Real.pi_gt_d2])
  have habs : |∫ s in (0 : ℝ)..s0, realFullTrace d t p s| ≤
      ∫ s in (0 : ℝ)..s0, (800 + (-Real.log s)) := by
    calc |∫ s in (0 : ℝ)..s0, realFullTrace d t p s|
        ≤ ∫ s in (0 : ℝ)..s0, |realFullTrace d t p s| :=
          intervalIntegral.abs_integral_le_integral_abs hs0_pos.le
      _ ≤ ∫ s in (0 : ℝ)..s0, (800 + (-Real.log s)) := by
          apply intervalIntegral.integral_mono_ae_restrict hs0_pos.le
            (realFullTrace_intervalIntegrable_sub hd_oo le_rfl hs0_pos.le hs0_pi).abs
            hdom_int
          have h0 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) s0)), s ≠ 0 :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [ae_restrict_mem measurableSet_Icc, h0] with s hs hs0
          exact hpt s ⟨lt_of_le_of_ne hs.1 hs0.symm, hs.2⟩
  have heval : ∫ s in (0 : ℝ)..s0, ((800 : ℝ) + (-Real.log s)) =
      800 * s0 + s0 * (1 - Real.log s0) := by
    rw [intervalIntegral.integral_add (f := fun _ => (800 : ℝ)) (g := fun s => -Real.log s)
      (continuous_const.intervalIntegrable _ _) intervalIntegral.intervalIntegrable_log'.neg,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, neg_log_integral_zero s0]
    ring
  rw [heval] at habs
  have hlog50 : -Real.log s0 ≤ 50 := by
    have : Real.log s0 = (-50 : ℝ) * Real.log 2 := by
      dsimp [s0]; rw [Real.log_zpow]; norm_num
    rw [this]
    linarith [log_two_le_one]
  have hs0_val : 800 * s0 + s0 * 51 ≤ 1 / 10 ^ 12 := by norm_num [s0]
  exact habs.trans (le_trans (by nlinarith [hs0_pos]) hs0_val)

/-! ### Part 3: Near-diagonal singular tail bound on `[d - 2^(-31), d + 2^(-31)]` for `realRegTrace` -/

private theorem centerZ_lipschitz_near_diag {s d : ℝ}
    (hs : s ∈ Icc (2 : ℝ) (31 / 10)) (hd : d ∈ Icc (2 : ℝ) (31 / 10)) :
    |centerZ s - centerZ d| ≤ 4 * |s - d| := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hA_lo : ∀ x ∈ Icc (2 : ℝ) (31 / 10), (1 : ℝ) ≤ centerA x := by
    intro x hx
    unfold centerA
    have hx2 : x / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hx.2, Real.pi_gt_d2]
    nlinarith [hx.1]
  have hArg_lo : ∀ x ∈ Icc (2 : ℝ) (31 / 10), (1 / 2 : ℝ) ≤ centerArg x := by
    intro x hx
    unfold centerArg
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [hA_lo x hx, Real.pi_lt_d2]
  have hArg_hi : ∀ x ∈ Icc (2 : ℝ) (31 / 10), centerArg x ≤ 1 := by
    intro x hx
    unfold centerArg centerA
    rw [div_le_iff₀ Real.pi_pos]
    have hsq : 0 ≤ (x - Real.pi) ^ 2 / Real.pi := div_nonneg (sq_nonneg _) Real.pi_pos.le
    have : 2 * (x * (1 - x / (2 * Real.pi))) = Real.pi - (x - Real.pi) ^ 2 / Real.pi := by
      field_simp [hpi_ne]; ring
    linarith
  have hA_lip : |centerA s - centerA d| ≤ |s - d| := by
    unfold centerA
    have heq : s * (1 - s / (2 * Real.pi)) - d * (1 - d / (2 * Real.pi)) =
        (s - d) * (1 - (s + d) / (2 * Real.pi)) := by ring
    rw [heq, abs_mul]
    have hfac : |1 - (s + d) / (2 * Real.pi)| ≤ 1 := by
      rw [abs_le]
      have hpos : 0 ≤ (s + d) / (2 * Real.pi) :=
        div_nonneg (by linarith [hs.1, hd.1]) (by positivity)
      have hle1 : (s + d) / (2 * Real.pi) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]; linarith [hs.2, hd.2, Real.pi_gt_d2]
      constructor <;> linarith
    calc |s - d| * |1 - (s + d) / (2 * Real.pi)| ≤ |s - d| * 1 :=
          mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ = |s - d| := mul_one _
  have hArg_lip : |centerArg s - centerArg d| ≤ |s - d| := by
    unfold centerArg
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
    have h2pi : (2 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    calc 2 * |centerA s - centerA d| / Real.pi
        = (2 / Real.pi) * |centerA s - centerA d| := by ring
      _ ≤ 1 * |s - d| := mul_le_mul h2pi hA_lip (abs_nonneg _) zero_le_one
      _ = |s - d| := one_mul _
  have hlog_lip : |Real.log (centerArg s) - Real.log (centerArg d)| ≤ 2 * |s - d| := by
    have hmean := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := Real.log)
      (fun x hx => Real.differentiableAt_log (by linarith [hx.1]))
      (fun x hx => by
        rw [Real.deriv_log, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hx.1])]
        have hinv : x⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx.1
        norm_num at hinv
        exact hinv)
      ⟨hArg_lo d hd, hArg_hi d hd⟩ ⟨hArg_lo s hs, hArg_hi s hs⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmean
    linarith [hArg_lip]
  have hs_ne : s ≠ 0 := by linarith [hs.1]
  have hd_ne : d ≠ 0 := by linarith [hd.1]
  have hden_s : 1 ≤ 1 - Real.log (centerArg s) := by
    have := Real.log_nonpos (by linarith [hArg_lo s hs]) (hArg_hi s hs)
    linarith
  have hden_d : 1 ≤ 1 - Real.log (centerArg d) := by
    have := Real.log_nonpos (by linarith [hArg_lo d hd]) (hArg_hi d hd)
    linarith
  unfold centerZ
  rw [if_neg hs_ne, if_neg hd_ne]
  have hsub : (1 - Real.log (centerArg s))⁻¹ - (1 - Real.log (centerArg d))⁻¹ =
      (Real.log (centerArg s) - Real.log (centerArg d)) /
        ((1 - Real.log (centerArg s)) * (1 - Real.log (centerArg d))) := by
    have h1 : 1 - Real.log (centerArg s) ≠ 0 := by linarith
    have h2 : 1 - Real.log (centerArg d) ≠ 0 := by linarith
    field_simp
  rw [hsub, abs_div, abs_of_pos (by positivity : 0 < (1 - Real.log (centerArg s)) * (1 - Real.log (centerArg d)))]
  have hprod : 1 ≤ (1 - Real.log (centerArg s)) * (1 - Real.log (centerArg d)) := by nlinarith
  calc |Real.log (centerArg s) - Real.log (centerArg d)| /
        ((1 - Real.log (centerArg s)) * (1 - Real.log (centerArg d)))
      ≤ |Real.log (centerArg s) - Real.log (centerArg d)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod
    _ = |Real.log (centerArg s) - Real.log (centerArg d)| := div_one _
    _ ≤ 4 * |s - d| := by linarith [abs_nonneg (s - d)]

private theorem centerPoly_abs_le_three {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |centerPolynomial newCoefficients x| ≤ 3 := by
  unfold centerPolynomial
  rw [show newCoefficients.length = 96 by decide]
  have hC : (Finset.range 96).sum (fun n => (chebWideWeight n : ℝ)) ≤ 3 := by
    exact_mod_cast chebWideWeight_cap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hC)
  rw [abs_mul]
  have h1 : |chebEval n (2 * x - 1)| ≤ (11 / 10 : ℝ) ^ n :=
    (chebEval_abs_le_one n (by linarith [hx.1]) (by linarith [hx.2])).trans
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 11 / 10))
  have h2 : (chebWideWeight n : ℝ) = |(newCoefficients.getD n 0 : ℝ)| * (11 / 10 : ℝ) ^ n := by
    unfold chebWideWeight; push_cast; rfl
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

private theorem centerPoly_deriv_abs_le_21 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |deriv (centerPolynomial newCoefficients) x| ≤ 21 := by
  have h1 : HasDerivAt (centerPolynomial newCoefficients)
      (deriv (centerPolynomial newCoefficients) x) x :=
    (centerPolynomial_hasDerivAt newCoefficients x).differentiableAt.hasDerivAt
  have hlim : Filter.Tendsto
      (fun h : ℝ => (centerPolynomial newCoefficients (x + h) - centerPolynomial newCoefficients x) / h)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv (centerPolynomial newCoefficients) x)) := by
    have ht := hasDerivAt_iff_tendsto_slope_zero.mp h1
    simpa [smul_eq_mul, div_eq_inv_mul] using ht
  have hnorm : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      |(centerPolynomial newCoefficients (x + h) - centerPolynomial newCoefficients x) / h| ≤ 21 := by
    have hopen : Ioo (0 : ℝ) 1 ∈ nhds x := IsOpen.mem_nhds isOpen_Ioo hx
    have hnhds : {h : ℝ | x + h ∈ Ioo (0 : ℝ) 1} ∈ nhds (0 : ℝ) := by
      have hc : Continuous (fun h : ℝ => x + h) := continuous_const.add continuous_id
      exact (hc.continuousAt (x := 0)).preimage_mem_nhds (by simpa using hopen)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hne
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
    rw [abs_div]
    have hlip := newCenterPolynomial_lipschitz hx hh
    rw [add_sub_cancel_left] at hlip
    exact (div_le_iff₀ (abs_pos.mpr hne)).2 (by simpa [mul_comm] using hlip)
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) hnorm

private theorem mono_lipschitz_scalar {zs zd Ps Pd Pds Pdd : ℝ}
    (hzs : zs ∈ Ioo (0 : ℝ) 1) (hzd : zd ∈ Ioo (0 : ℝ) 1)
    (hPs : |Ps| ≤ 3) (hPds : |Pds| ≤ 21)
    (hPlip : |Ps - Pd| ≤ 21 * |zs - zd|) (hPdlip : |Pds - Pdd| ≤ 900 * |zs - zd|) :
    |(1 - zs * Ps - zs ^ 2 * (Ps + zs * Pds)) -
     (1 - zd * Pd - zd ^ 2 * (Pd + zd * Pdd))| ≤ 1100 * |zs - zd| := by
  have hzs_a : |zs| ≤ 1 := by rw [abs_of_pos hzs.1]; exact hzs.2.le
  have hzd_a : |zd| ≤ 1 := by rw [abs_of_pos hzd.1]; exact hzd.2.le
  have hdiff : (1 - zs * Ps - zs ^ 2 * (Ps + zs * Pds)) -
      (1 - zd * Pd - zd ^ 2 * (Pd + zd * Pdd)) =
      -((zs - zd) * Ps + zd * (Ps - Pd)) -
      ((zs - zd) * (zs + zd) * Ps + zd ^ 2 * (Ps - Pd)) -
      ((zs - zd) * (zs ^ 2 + zs * zd + zd ^ 2) * Pds + zd ^ 3 * (Pds - Pdd)) := by ring
  rw [hdiff]
  have ht1 : |(zs - zd) * Ps + zd * (Ps - Pd)| ≤ 24 * |zs - zd| := by
    calc _ ≤ |(zs - zd) * Ps| + |zd * (Ps - Pd)| := abs_add _ _
      _ = |zs - zd| * |Ps| + |zd| * |Ps - Pd| := by rw [abs_mul, abs_mul]
      _ ≤ |zs - zd| * 3 + 1 * (21 * |zs - zd|) := by nlinarith [abs_nonneg (zs - zd), abs_nonneg (Ps - Pd)]
      _ = 24 * |zs - zd| := by ring
  have ht2 : |(zs - zd) * (zs + zd) * Ps + zd ^ 2 * (Ps - Pd)| ≤ 27 * |zs - zd| := by
    have hsum : |zs + zd| ≤ 2 := by linarith [abs_add zs zd]
    have hzd2 : |zd ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg zd]
    calc _ ≤ |(zs - zd) * (zs + zd) * Ps| + |zd ^ 2 * (Ps - Pd)| := abs_add _ _
      _ = |zs - zd| * |zs + zd| * |Ps| + |zd ^ 2| * |Ps - Pd| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |zs - zd| * 2 * 3 + 1 * (21 * |zs - zd|) := by
        have ha : |zs - zd| * |zs + zd| ≤ |zs - zd| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        have hb : |zs - zd| * |zs + zd| * |Ps| ≤ (|zs - zd| * 2) * 3 :=
          mul_le_mul ha hPs (abs_nonneg _) (by positivity)
        nlinarith [abs_nonneg (Ps - Pd)]
      _ = 27 * |zs - zd| := by ring
  have ht3 : |(zs - zd) * (zs ^ 2 + zs * zd + zd ^ 2) * Pds + zd ^ 3 * (Pds - Pdd)| ≤ 963 * |zs - zd| := by
    have hquad : |zs ^ 2 + zs * zd + zd ^ 2| ≤ 3 := by
      rw [abs_of_pos (by nlinarith [hzs.1, hzd.1])]
      nlinarith [hzs.1, hzs.2, hzd.1, hzd.2]
    have hzd3 : |zd ^ 3| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg zd, sq_nonneg |zd|]
    calc _ ≤ |(zs - zd) * (zs ^ 2 + zs * zd + zd ^ 2) * Pds| + |zd ^ 3 * (Pds - Pdd)| := abs_add _ _
      _ = |zs - zd| * |zs ^ 2 + zs * zd + zd ^ 2| * |Pds| + |zd ^ 3| * |Pds - Pdd| := by
        rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |zs - zd| * 3 * 21 + 1 * (900 * |zs - zd|) := by
        have ha : |zs - zd| * |zs ^ 2 + zs * zd + zd ^ 2| ≤ |zs - zd| * 3 :=
          mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
        have hb : |zs - zd| * |zs ^ 2 + zs * zd + zd ^ 2| * |Pds| ≤ (|zs - zd| * 3) * 21 :=
          mul_le_mul ha hPds (abs_nonneg _) (by positivity)
        nlinarith [abs_nonneg (Pds - Pdd)]
      _ = 963 * |zs - zd| := by ring
  have htri1 := abs_sub (-((zs - zd) * Ps + zd * (Ps - Pd)) -
      ((zs - zd) * (zs + zd) * Ps + zd ^ 2 * (Ps - Pd)))
      ((zs - zd) * (zs ^ 2 + zs * zd + zd ^ 2) * Pds + zd ^ 3 * (Pds - Pdd))
  have htri2 := abs_sub (-((zs - zd) * Ps + zd * (Ps - Pd)))
      ((zs - zd) * (zs + zd) * Ps + zd ^ 2 * (Ps - Pd))
  rw [abs_neg] at htri2
  linarith [abs_nonneg (zs - zd)]

private theorem initial_slope_lipschitz_near_diag {s d : ℝ}
    (hs : s ∈ Icc (2 : ℝ) (31 / 10)) (hd : d ∈ Icc (2 : ℝ) (31 / 10)) :
    |deriv initialNewtonProfile s - deriv initialNewtonProfile d| ≤ 10000 * |s - d| := by
  have hpi : (31 / 10 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs_oo : s ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd_oo : d ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hzs : centerZ s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, centerZ_lt_one_interior hs_oo.1 hs_oo.2⟩
    unfold centerZ
    rw [if_neg hs_oo.1.ne']
    have hA : centerArg s ≤ 1 := by
      unfold centerArg centerA
      rw [div_le_iff₀ Real.pi_pos]
      have hsq : 0 ≤ (s - Real.pi) ^ 2 / Real.pi := div_nonneg (sq_nonneg _) Real.pi_pos.le
      have : 2 * (s * (1 - s / (2 * Real.pi))) = Real.pi - (s - Real.pi) ^ 2 / Real.pi := by
        field_simp [hpi_ne]; ring
      linarith
    have hlog := Real.log_nonpos (centerArg_pos_interior hs_oo).le hA
    exact inv_pos.mpr (by linarith)
  have hzd : centerZ d ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, centerZ_lt_one_interior hd_oo.1 hd_oo.2⟩
    unfold centerZ
    rw [if_neg hd_oo.1.ne']
    have hA : centerArg d ≤ 1 := by
      unfold centerArg centerA
      rw [div_le_iff₀ Real.pi_pos]
      have hsq : 0 ≤ (d - Real.pi) ^ 2 / Real.pi := div_nonneg (sq_nonneg _) Real.pi_pos.le
      have : 2 * (d * (1 - d / (2 * Real.pi))) = Real.pi - (d - Real.pi) ^ 2 / Real.pi := by
        field_simp [hpi_ne]; ring
      linarith
    have hlog := Real.log_nonpos (centerArg_pos_interior hd_oo).le hA
    exact inv_pos.mpr (by linarith)
  rw [initial_profile_deriv_eq_mono hs_oo, initial_profile_deriv_eq_mono hd_oo]
  have hPs : |centerPolynomial newCoefficients (centerZ s)| ≤ 3 := centerPoly_abs_le_three hzs
  have hPd : |centerPolynomial newCoefficients (centerZ d)| ≤ 3 := centerPoly_abs_le_three hzd
  have hPds : |deriv (centerPolynomial newCoefficients) (centerZ s)| ≤ 21 := centerPoly_deriv_abs_le_21 hzs
  have hPdd : |deriv (centerPolynomial newCoefficients) (centerZ d)| ≤ 21 := centerPoly_deriv_abs_le_21 hzd
  have hPlip : |centerPolynomial newCoefficients (centerZ s) - centerPolynomial newCoefficients (centerZ d)| ≤
      21 * |centerZ s - centerZ d| := newCenterPolynomial_lipschitz hzd hzs
  have hPdlip : |deriv (centerPolynomial newCoefficients) (centerZ s) -
      deriv (centerPolynomial newCoefficients) (centerZ d)| ≤
      900 * |centerZ s - centerZ d| := newCenterPolynomial_deriv_lipschitz hzd hzs
  have hzlip : |centerZ s - centerZ d| ≤ 4 * |s - d| := centerZ_lipschitz_near_diag hs hd
  have hmono_d : |monoExpr newCoefficients (centerZ d)| ≤ 30 := by
    rw [monoExpr_eq]
    have hzd_a : |centerZ d| ≤ 1 := by rw [abs_of_pos hzd.1]; exact hzd.2.le
    have h1 := abs_sub (1 - centerZ d * centerPolynomial newCoefficients (centerZ d))
      (centerZ d ^ 2 * (centerPolynomial newCoefficients (centerZ d) +
        centerZ d * deriv (centerPolynomial newCoefficients) (centerZ d)))
    have h2 := abs_sub 1 (centerZ d * centerPolynomial newCoefficients (centerZ d))
    have h3 : |centerZ d * centerPolynomial newCoefficients (centerZ d)| ≤ 3 := by
      rw [abs_mul]; nlinarith [abs_nonneg (centerZ d), abs_nonneg (centerPolynomial newCoefficients (centerZ d))]
    have h4 : |centerZ d ^ 2 * (centerPolynomial newCoefficients (centerZ d) +
        centerZ d * deriv (centerPolynomial newCoefficients) (centerZ d))| ≤ 24 := by
      rw [abs_mul, abs_pow]
      have h4a : |centerZ d| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (centerZ d)]
      have h4b : |centerPolynomial newCoefficients (centerZ d) +
          centerZ d * deriv (centerPolynomial newCoefficients) (centerZ d)| ≤ 24 := by
        have := abs_add (centerPolynomial newCoefficients (centerZ d))
          (centerZ d * deriv (centerPolynomial newCoefficients) (centerZ d))
        rw [abs_mul] at this
        nlinarith [abs_nonneg (centerZ d), abs_nonneg (deriv (centerPolynomial newCoefficients) (centerZ d))]
      nlinarith [abs_nonneg (centerPolynomial newCoefficients (centerZ d) +
        centerZ d * deriv (centerPolynomial newCoefficients) (centerZ d))]
    linarith [abs_one (α := ℝ)]
  have hmono_lip : |monoExpr newCoefficients (centerZ s) - monoExpr newCoefficients (centerZ d)| ≤
      1100 * |centerZ s - centerZ d| := by
    rw [monoExpr_eq, monoExpr_eq]
    exact mono_lipschitz_scalar hzs hzd hPs hPds hPlip hPdlip
  have hsplit : (1 - s / Real.pi) * monoExpr newCoefficients (centerZ s) -
      (1 - d / Real.pi) * monoExpr newCoefficients (centerZ d) =
      (1 - s / Real.pi) * (monoExpr newCoefficients (centerZ s) - monoExpr newCoefficients (centerZ d)) -
      ((s - d) / Real.pi) * monoExpr newCoefficients (centerZ d) := by ring
  rw [hsplit]
  have h1s : |1 - s / Real.pi| ≤ 1 := by
    rw [abs_le]
    have hpos : 0 ≤ s / Real.pi := div_nonneg hs_oo.1.le Real.pi_pos.le
    have hle : s / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 hs_oo.2.le
    constructor <;> linarith
  have hpi1 : (1 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_d2])
  have htri := abs_sub
    ((1 - s / Real.pi) * (monoExpr newCoefficients (centerZ s) - monoExpr newCoefficients (centerZ d)))
    (((s - d) / Real.pi) * monoExpr newCoefficients (centerZ d))
  rw [abs_mul, abs_mul, abs_div, abs_of_pos Real.pi_pos] at htri
  have ha : |1 - s / Real.pi| * |monoExpr newCoefficients (centerZ s) - monoExpr newCoefficients (centerZ d)| ≤
      4400 * |s - d| := by
    calc _ ≤ 1 * (1100 * |centerZ s - centerZ d|) := mul_le_mul h1s hmono_lip (abs_nonneg _) zero_le_one
      _ = 1100 * |centerZ s - centerZ d| := one_mul _
      _ ≤ 1100 * (4 * |s - d|) := by linarith
      _ = 4400 * |s - d| := by ring
  have hb : |s - d| / Real.pi * |monoExpr newCoefficients (centerZ d)| ≤ 30 * |s - d| := by
    have hdiv : |s - d| / Real.pi ≤ |s - d| := by
      rw [div_eq_mul_inv]
      calc |s - d| * Real.pi⁻¹ ≤ |s - d| * 1 :=
            mul_le_mul_of_nonneg_left (by simpa [one_div] using hpi1) (abs_nonneg _)
        _ = |s - d| := mul_one _
    have := mul_le_mul hdiv hmono_d (abs_nonneg _) (abs_nonneg _)
    linarith
  linarith [abs_nonneg (s - d)]

theorem near_diagonal_regTrace_bound {d : ℝ} (hd : d ∈ Icc (5 / 2 : ℝ) 3) :
    let G := initialNewtonProfile
    let t := G d
    let p := deriv G d
    let δ : ℝ := (2 : ℝ) ^ (-31 : ℤ)
    |∫ s in (d - δ)..(d + δ), realRegTrace d t p s| ≤ 1 / 10 ^ 12 := by
  intro G t p δ
  have hδ_pos : 0 < (2 : ℝ) ^ (-31 : ℤ) := by positivity
  have hδ_le : (2 : ℝ) ^ (-31 : ℤ) ≤ 1 / 100 := by norm_num
  have hd_oo : d ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hd.1], by linarith [hd.2, Real.pi_gt_d2]⟩
  have ht_rng : 0 ≤ t ∧ t ≤ 16 := initialNewtonProfile_range_Icc ⟨hd_oo.1.le, hd_oo.2.le⟩
  have hpi_coef : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hdom_int : IntervalIntegrable
      (fun s => (10000 * δ) * (60 + 2 * (-Real.log |s - d|))) volume (d - δ) (d + δ) := by
    have hlog : IntervalIntegrable (fun s => Real.log |s - d|) volume (d - δ) (d + δ) := by
      simpa [Real.log_abs] using log_shift_intervalIntegrable d (d - δ) (d + δ)
    exact ((continuous_const.intervalIntegrable _ _).add (hlog.neg.const_mul 2)).const_mul _
  have hpt : ∀ s ∈ Icc (d - δ) (d + δ), s ≠ d →
      |realRegTrace d t p s| ≤ (10000 * δ) * (60 + 2 * (-Real.log |s - d|)) := by
    intro s hs hne
    have hsd_abs : |s - d| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsd_le_100 : |s - d| ≤ 1 / 100 := hsd_abs.trans hδ_le
    have hs_cc : s ∈ Icc (2 : ℝ) (31 / 10) := by
      have hab := abs_le.mp hsd_le_100
      exact ⟨by linarith [hd.1, hab.1], by linarith [hd.2, hab.2]⟩
    have hd_cc : d ∈ Icc (2 : ℝ) (31 / 10) := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hs_oo : s ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hs_cc.1], by linarith [hs_cc.2, Real.pi_gt_d2]⟩
    have hGs := initialNewtonProfile_range_Icc ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hexp : Real.exp (-G s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hGs.1])
    have hN_lo : (1 / 2 : ℝ) ≤ kernelN s (G s) := by
      have h1 := kernelN_angular_minorant (y := G s) (by rw [abs_of_pos hs_oo.1]; exact hs_oo.2.le)
      have hs2 : (4 : ℝ) ≤ s ^ 2 := by nlinarith [hs_cc.1]
      nlinarith
    have hN_pos : 0 < kernelN s (G s) := lt_of_lt_of_le (by norm_num) hN_lo
    have hN_hi : kernelN s (G s) ≤ Real.cosh 16 + 1 := by
      unfold kernelN
      have hc : Real.cosh (G s) ≤ Real.cosh 16 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hGs.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; exact hGs.2)
      linarith [Real.neg_one_le_cos s]
    have hty : |t - G s| ≤ 16 := abs_le.mpr ⟨by linarith [ht_rng.1, hGs.2], by linarith [ht_rng.2, hGs.1]⟩
    have hsd_pos : 0 < |s - d| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hDm_lo : (1 / 5 : ℝ) * (s - d) ^ 2 ≤ kernelDminus d t s (G s) := by
      unfold kernelDminus
      have h1 := kernelN_angular_minorant (s := s - d) (y := t - G s)
        (by linarith [hsd_le_100, Real.pi_gt_d2])
      unfold kernelN at h1
      nlinarith [sq_nonneg (s - d)]
    have hDm_pos : 0 < kernelDminus d t s (G s) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hDm_lo
    have hDm_hi : kernelDminus d t s (G s) ≤ Real.cosh 16 + 1 := by
      unfold kernelDminus
      have hc : Real.cosh (t - G s) ≤ Real.cosh 16 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; exact hty)
      linarith [Real.neg_one_le_cos (s - d)]
    have hlogN : |Real.log (kernelN s (G s))| ≤ 17 := by
      rw [abs_le]
      have hlo : -17 ≤ Real.log (kernelN s (G s)) := by
        calc (-17 : ℝ) ≤ -Real.log 2 := by linarith [log_two_le_one]
          _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log (kernelN s (G s)) := Real.log_le_log (by norm_num) hN_lo
      exact ⟨hlo, log_upper_of_le_exp17 hN_pos hN_hi⟩
    have hlogDm : |Real.log (kernelDminus d t s (G s))| ≤ 17 + 2 * (-Real.log |s - d|) := by
      have hlog_neg : Real.log |s - d| ≤ 0 := Real.log_nonpos hsd_pos.le (by linarith [hsd_le_100])
      rw [abs_le]
      constructor
      · have h5 : Real.log (1 / 5 : ℝ) ≥ -2 := by
          rw [one_div, Real.log_inv]
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 5) five_le_exp_two
          rw [Real.log_exp] at this
          linarith
        have hl := Real.log_le_log
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 5) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hDm_lo
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hne)), Real.log_pow,
          ← Real.log_abs (s - d)] at hl
        push_cast at hl
        linarith
      · linarith [log_upper_of_le_exp17 hDm_pos hDm_hi]
    rw [realRegTrace_eq_exp_log hs_oo hN_pos.le hDm_pos.le, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hlip : |deriv G s - p| ≤ 10000 * δ := by
      calc |deriv G s - p| ≤ 10000 * |s - d| := initial_slope_lipschitz_near_diag hs_cc hd_cc
        _ ≤ 10000 * δ := by linarith
    have hfac : |t + (Real.log (kernelN s (G s)) - Real.log (kernelDminus d t s (G s)))| ≤
        60 + 2 * (-Real.log |s - d|) := by
      have h1 := abs_add t (Real.log (kernelN s (G s)) - Real.log (kernelDminus d t s (G s)))
      have h2 := abs_sub (Real.log (kernelN s (G s))) (Real.log (kernelDminus d t s (G s)))
      rw [abs_of_nonneg ht_rng.1] at h1
      linarith
    have hprod1 : Real.exp (-G s) * |deriv G s - p| ≤ 10000 * δ := by
      calc _ ≤ 1 * (10000 * δ) := mul_le_mul hexp hlip (abs_nonneg _) zero_le_one
        _ = 10000 * δ := one_mul _
    exact mul_le_mul hprod1 hfac (abs_nonneg _) (by positivity)
  have hle : d - δ ≤ d + δ := by linarith [hδ_pos]
  have hd_lo0 : 0 ≤ d - δ := by
    calc (0 : ℝ) ≤ 5 / 2 - 1 / 100 := by norm_num
      _ ≤ d - δ := sub_le_sub hd.1 hδ_le
  have hd_hipi : d + δ ≤ Real.pi := by
    calc d + δ ≤ 3 + 1 / 100 := add_le_add hd.2 hδ_le
      _ ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hint_reg : IntervalIntegrable (realRegTrace d t p) volume (d - δ) (d + δ) :=
    realRegTrace_intervalIntegrable_sub hd_oo hd_lo0 hle hd_hipi
  have habs : |∫ s in (d - δ)..(d + δ), realRegTrace d t p s| ≤
      ∫ s in (d - δ)..(d + δ), (10000 * δ) * (60 + 2 * (-Real.log |s - d|)) := by
    calc |∫ s in (d - δ)..(d + δ), realRegTrace d t p s|
        ≤ ∫ s in (d - δ)..(d + δ), |realRegTrace d t p s| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ s in (d - δ)..(d + δ), (10000 * δ) * (60 + 2 * (-Real.log |s - d|)) := by
          apply intervalIntegral.integral_mono_ae_restrict hle hint_reg.abs hdom_int
          have hne : ∀ᵐ s ∂(volume.restrict (Icc (d - δ) (d + δ))), s ≠ d :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hsd
          exact hpt s hs hsd
  have hshift : ∫ s in (d - δ)..(d + δ), (-Real.log |s - d|) = 2 * (δ * (1 - Real.log δ)) := by
    have h1 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => -Real.log |u|) d (a := d - δ) (b := d + δ)
    simp only [show d - δ - d = -δ by ring, show d + δ - d = δ by ring] at h1
    rw [h1]
    have hint1 : IntervalIntegrable (fun u : ℝ => -Real.log |u|) volume (-δ) 0 := by
      simpa [Real.log_abs] using (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := 0)).neg
    have hint2 : IntervalIntegrable (fun u : ℝ => -Real.log |u|) volume 0 δ := by
      simpa [Real.log_abs] using (intervalIntegral.intervalIntegrable_log' (a := 0) (b := δ)).neg
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpos_int : ∫ u in (0 : ℝ)..δ, (-Real.log |u|) = δ * (1 - Real.log δ) := by
      rw [← neg_log_integral_zero δ]
      apply intervalIntegral.integral_congr_ae
      have h0 : ∀ᵐ (u : ℝ) ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with u hu hmem
      rw [uIoc_of_le hδ_pos.le] at hmem
      rw [abs_of_pos hmem.1]
    have hneg_int : ∫ u in (-δ)..(0 : ℝ), (-Real.log |u|) = δ * (1 - Real.log δ) := by
      have hsub := intervalIntegral.integral_comp_neg (fun u : ℝ => -Real.log |u|) (a := -δ) (b := 0)
      simp only [neg_zero, neg_neg, abs_neg] at hsub
      rw [hsub, hpos_int]
    linarith
  have heval : ∫ s in (d - δ)..(d + δ), (10000 * δ) * (60 + 2 * (-Real.log |s - d|)) =
      (10000 * δ) * (120 * δ + 4 * (δ * (1 - Real.log δ))) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hlog : IntervalIntegrable (fun s => -Real.log |s - d|) volume (d - δ) (d + δ) := by
      simpa [Real.log_abs] using (log_shift_intervalIntegrable d (d - δ) (d + δ)).neg
    rw [intervalIntegral.integral_add (f := fun _ => (60 : ℝ)) (g := fun s => 2 * (-Real.log |s - d|))
      (continuous_const.intervalIntegrable _ _) (hlog.const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hshift]
    ring
  rw [heval] at habs
  have hlog31 : -Real.log δ ≤ 31 := by
    have : Real.log δ = (-31 : ℝ) * Real.log 2 := by
      dsimp [δ]; rw [Real.log_zpow]; norm_num
    rw [this]
    linarith [log_two_le_one]
  have hmid : (10000 * δ) * (120 * δ + 4 * (δ * (1 - Real.log δ))) ≤
      (10000 * δ) * (120 * δ + 4 * (δ * 32)) := by
    have h1 : δ * (1 - Real.log δ) ≤ δ * 32 := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbound : (10000 * δ) * (120 * δ + 4 * (δ * 32)) ≤ 1 / 10 ^ 12 := by
    norm_num [δ]
  exact habs.trans (hmid.trans hbound)

#print axioms initialTraceForcing_eq_full_integral
#print axioms near_origin_fullTrace_bound
#print axioms near_diagonal_regTrace_bound

end VortexM2
