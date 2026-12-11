import VortexM2.NearModulusBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory
namespace VortexM2

/-- Pointwise bound on `|kernelW d t₁ s y₁ - kernelW d t₀ s y₀|` in the near-source region
`0 < s < min(4d, π)`, `s ≠ d`, `s ≠ 2π - d`. -/
theorem near_deltaW_pointwise {d s t₀ t₁ y₀ y₁ r : ℝ}
    (hd : 0 < d) (hdπ : d ≤ Real.pi)
    (hs0 : 0 < s) (hs4 : s ≤ 4 * d) (hsπ : s < Real.pi)
    (hmiss : s ≠ d) (hr0 : 0 < r)
    (hdt : |t₁ - t₀| ≤ r * d) (hdy : |y₁ - y₀| ≤ r * s) :
    |kernelW d t₁ s y₁ - kernelW d t₀ s y₀| ≤
      (4 * r + 6 * r * d + 8 * r * s) +
      2 * Real.log (1 + 5 * r * d / |s - d|) +
      2 * Real.log (1 + 5 * r * d / (s + d)) +
      2 * Real.log (1 + 5 * r * d / (2 * Real.pi - d - s)) := by
  have hdv : |(t₁ - y₁) - (t₀ - y₀)| ≤ r * d + r * s := by
    calc
      |(t₁ - y₁) - (t₀ - y₀)| = |(t₁ - t₀) - (y₁ - y₀)| := by congr 1; ring
      _ ≤ |t₁ - t₀| + |y₁ - y₀| := abs_sub _ _
      _ ≤ r * d + r * s := add_le_add hdt hdy
  have hdv5 : |(t₁ - y₁) - (t₀ - y₀)| ≤ 5 * r * d := by
    have : r * s ≤ 4 * r * d := by nlinarith
    linarith
  -- Term 1: |2 t₁ - 2 t₀| ≤ 2 r d
  have hT1 : |2 * t₁ - 2 * t₀| ≤ 2 * r * d := by
    rw [show 2 * t₁ - 2 * t₀ = 2 * (t₁ - t₀) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Term 2: 2 |log N(s, y₁) - log N(s, y₀)| ≤ 4 r + 4 r s
  have hT2 : |2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀)| ≤ 4 * r + 4 * r * s := by
    rw [show 2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀) =
        2 * (Real.log (kernelN s y₁) - Real.log (kernelN s y₀)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hN := log_kernelN_vertical_displacement (v₀ := y₀) (v₁ := y₁) (α := s)
      hs0.ne' (by rw [abs_of_pos hs0]; exact hsπ.le)
    rw [abs_of_pos hs0] at hN
    have hlog_le : Real.log (1 + |y₁ - y₀| / s) ≤ r := by
      have h1 : Real.log (1 + |y₁ - y₀| / s) ≤ |y₁ - y₀| / s := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + |y₁ - y₀| / s by positivity)
        linarith
      have h2 : |y₁ - y₀| / s ≤ r := (div_le_iff₀ hs0).mpr (by linarith)
      exact h1.trans h2
    linarith
  -- Term 3: |log D₋(y₁) - log D₋(y₀)| ≤ 2 log(1 + 5rd / |s - d|) + 2 (rd + rs)
  have hT3 : |Real.log (kernelDminus d t₁ s y₁) - Real.log (kernelDminus d t₀ s y₀)| ≤
      2 * Real.log (1 + 5 * r * d / |s - d|) + 2 * (r * d + r * s) := by
    have hsd_ne : s - d ≠ 0 := sub_ne_zero.mpr hmiss
    have hsd_pi : |s - d| ≤ Real.pi := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hD := log_kernelN_vertical_displacement (v₀ := t₀ - y₀) (v₁ := t₁ - y₁) (α := s - d)
      hsd_ne hsd_pi
    have hlog_mono : Real.log (1 + |(t₁ - y₁) - (t₀ - y₀)| / |s - d|) ≤
        Real.log (1 + 5 * r * d / |s - d|) := by
      apply Real.log_le_log (by positivity)
      exact add_le_add_left (div_le_div_of_nonneg_right hdv5 (abs_nonneg _)) 1
    change |Real.log (kernelN (s - d) (t₁ - y₁)) - Real.log (kernelN (s - d) (t₀ - y₀))| ≤ _
    linarith
  -- Term 4: |log D₊(y₁) - log D₊(y₀)| ≤ 2 log(1 + 5rd/(s+d)) + 2 log(1 + 5rd/(2π-d-s)) + 2(rd+rs)
  have hT4 : |Real.log (kernelDplus d t₁ s y₁) - Real.log (kernelDplus d t₀ s y₀)| ≤
      2 * Real.log (1 + 5 * r * d / (s + d)) +
      2 * Real.log (1 + 5 * r * d / (2 * Real.pi - d - s)) +
      2 * (r * d + r * s) := by
    have hpos1 : 0 < s + d := by linarith
    have hpos2 : 0 < 2 * Real.pi - d - s := by linarith
    have hlog1_nn : 0 ≤ Real.log (1 + 5 * r * d / (s + d)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hlog2_nn : 0 ≤ Real.log (1 + 5 * r * d / (2 * Real.pi - d - s)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    by_cases hsd : s + d ≤ Real.pi
    · have hD := log_kernelN_vertical_displacement (v₀ := t₀ - y₀) (v₁ := t₁ - y₁) (α := s + d)
        hpos1.ne' (by rw [abs_of_pos hpos1]; exact hsd)
      rw [abs_of_pos hpos1] at hD
      have hlog_mono : Real.log (1 + |(t₁ - y₁) - (t₀ - y₀)| / (s + d)) ≤
          Real.log (1 + 5 * r * d / (s + d)) := by
        apply Real.log_le_log (by positivity)
        exact add_le_add_left (div_le_div_of_nonneg_right hdv5 hpos1.le) 1
      change |Real.log (kernelN (s + d) (t₁ - y₁)) - Real.log (kernelN (s + d) (t₀ - y₀))| ≤ _
      linarith
    · push_neg at hsd
      have hα_pi : |2 * Real.pi - d - s| ≤ Real.pi := by
        rw [abs_of_pos hpos2]; linarith
      have hD := log_kernelN_vertical_displacement (v₀ := t₀ - y₀) (v₁ := t₁ - y₁)
        (α := 2 * Real.pi - d - s) hpos2.ne' hα_pi
      rw [abs_of_pos hpos2] at hD
      have heq (v : ℝ) : kernelN (2 * Real.pi - d - s) v = kernelN (s + d) v := by
        unfold kernelN
        have hcos : Real.cos (2 * Real.pi - d - s) = Real.cos (s + d) := by
          rw [show 2 * Real.pi - d - s = 2 * Real.pi - (s + d) by ring, Real.cos_two_pi_sub]
        rw [hcos]
      rw [heq, heq] at hD
      have hlog_mono : Real.log (1 + |(t₁ - y₁) - (t₀ - y₀)| / (2 * Real.pi - d - s)) ≤
          Real.log (1 + 5 * r * d / (2 * Real.pi - d - s)) := by
        apply Real.log_le_log (by positivity)
        exact add_le_add_left (div_le_div_of_nonneg_right hdv5 hpos2.le) 1
      change |Real.log (kernelN (s + d) (t₁ - y₁)) - Real.log (kernelN (s + d) (t₀ - y₀))| ≤ _
      linarith
  have hsplit : kernelW d t₁ s y₁ - kernelW d t₀ s y₀ =
      (2 * t₁ - 2 * t₀) +
      (2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀)) -
      (Real.log (kernelDminus d t₁ s y₁) - Real.log (kernelDminus d t₀ s y₀)) -
      (Real.log (kernelDplus d t₁ s y₁) - Real.log (kernelDplus d t₀ s y₀)) := by
    unfold kernelW; ring
  rw [hsplit]
  have htri1 := abs_sub ((2 * t₁ - 2 * t₀) +
      (2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀)) -
      (Real.log (kernelDminus d t₁ s y₁) - Real.log (kernelDminus d t₀ s y₀)))
      (Real.log (kernelDplus d t₁ s y₁) - Real.log (kernelDplus d t₀ s y₀))
  have htri2 := abs_sub ((2 * t₁ - 2 * t₀) +
      (2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀)))
      (Real.log (kernelDminus d t₁ s y₁) - Real.log (kernelDminus d t₀ s y₀))
  have htri3 := abs_add_le (2 * t₁ - 2 * t₀)
      (2 * Real.log (kernelN s y₁) - 2 * Real.log (kernelN s y₀))
  linarith

/-- Scaled integral bound: for `0 < d`, `0 < r ≤ 1/100`, `0 ≤ L ≤ 4 * d`,
`∫_0^L log(1 + 5 r d / x) dx ≤ 5 r d (1 - log r)`. -/
theorem log_scaled_shift_integral_le {d r L : ℝ}
    (hd : 0 < d) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hL0 : 0 ≤ L) (hL4 : L ≤ 4 * d) :
    (∫ x in (0 : ℝ)..L, Real.log (1 + 5 * r * d / x)) ≤ 5 * r * d * (1 - Real.log r) := by
  rcases eq_or_lt_of_le hL0 with rfl | hLpos
  · simp only [intervalIntegral.integral_same]
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    nlinarith [mul_pos hr0 hd]
  · have h5rd : 0 < 5 * r * d := by positivity
    have h1 := log_one_add_shift_bound h5rd hLpos
    have hratio : 1 + L / (5 * r * d) ≤ 1 / r := by
      have hL_div : L / (5 * r * d) ≤ (4 * d) / (5 * r * d) :=
        div_le_div_of_nonneg_right hL4 h5rd.le
      have h4eq : (4 * d) / (5 * r * d) = 4 / (5 * r) := by field_simp [hd.ne', hr0.ne']; ring
      have h1_le : (1 : ℝ) ≤ 1 / (5 * r) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * r)]; linarith
      have heq : 1 / (5 * r) + 4 / (5 * r) = 1 / r := by field_simp [hr0.ne']; ring
      linarith
    have hlog : Real.log (1 + L / (5 * r * d)) ≤ -Real.log r := by
      calc
        Real.log (1 + L / (5 * r * d)) ≤ Real.log (1 / r) :=
          Real.log_le_log (by positivity) hratio
        _ = -Real.log r := by rw [one_div, Real.log_inv]
    have h2 := mul_le_mul_of_nonneg_left (show 1 + Real.log (1 + L / (5 * r * d)) ≤ 1 - Real.log r by linarith) h5rd.le
    exact h1.trans h2

/-- Shifted antitone integral bound: for `0 ≤ a`, `0 ≤ L ≤ 4 d`, `0 < r ≤ 1/100`,
`∫_a^{a + L} log(1 + 5 r d / x) dx ≤ 5 r d (1 - log r)`. -/
theorem log_shifted_antitone_integral_le {d r a L : ℝ}
    (hd : 0 < d) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (ha : 0 ≤ a) (hL0 : 0 ≤ L) (hL4 : L ≤ 4 * d) :
    (∫ x in a..(a + L), Real.log (1 + 5 * r * d / x)) ≤ 5 * r * d * (1 - Real.log r) := by
  have h5rd : 0 < 5 * r * d := by positivity
  have hi0 : IntervalIntegrable (fun x : ℝ => Real.log (1 + 5 * r * d / x)) volume 0 L :=
    log_one_add_ratio_intervalIntegrable h5rd hL0
  have hcomp : (∫ x in (0 : ℝ)..L, Real.log (1 + 5 * r * d / (x + a))) =
      ∫ x in a..(a + L), Real.log (1 + 5 * r * d / x) := by
    rw [intervalIntegral.integral_comp_add_right (fun x => Real.log (1 + 5 * r * d / x)) a]
    simp only [zero_add, add_zero, add_comm]
  rw [← hcomp]
  have hi_shift : IntervalIntegrable (fun x : ℝ => Real.log (1 + 5 * r * d / (x + a))) volume 0 L := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simpa using hi0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hL0]
      intro x hx
      have hxp : 0 < x + a := by linarith [hx.1]
      have harg : 0 < 1 + 5 * r * d / (x + a) := by positivity
      exact ((continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        hxp.ne')).log harg.ne').continuousWithinAt
  have hmono : (∫ x in (0 : ℝ)..L, Real.log (1 + 5 * r * d / (x + a))) ≤
      ∫ x in (0 : ℝ)..L, Real.log (1 + 5 * r * d / x) := by
    simp_rw [intervalIntegral.integral_of_le hL0]
    apply integral_mono_ae hi_shift.1 hi0.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxp : 0 < x := hx.1
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (div_le_div_of_nonneg_left h5rd.le hxp (by linarith)) 1
  exact hmono.trans (log_scaled_shift_integral_le hd hr0 hr1 hL0 hL4)

/-- Complete integral of the near-source `ΔW` majorant on `[0, S]` (`eq:near-DeltaW`):
`∫_0^S (4r + 6rd + 8rs + 2 log(1 + 5rd/|s-d|) + 2 log(1 + 5rd/(s+d)) + 2 log(1 + 5rd/(2π-d-s))) ds
  ≤ r d (86 + 88 d) (1 - log r)`. -/
theorem near_deltaW_majorant_integral {d r S : ℝ}
    (hd : 0 < d) (hdπ : d ≤ Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hS0 : 0 ≤ S) (hS4 : S ≤ 4 * d) (hSπ : S ≤ Real.pi) :
    (∫ s in (0 : ℝ)..S, (4 * r + 6 * r * d + 8 * r * s)) +
    2 * (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / |s - d|)) +
    2 * (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (s + d))) +
    2 * (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))) ≤
      r * d * (86 + 88 * d) * (1 - Real.log r) := by
  have h5rd : 0 < 5 * r * d := by positivity
  have hlog_ge1 : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  -- Piece A: polynomial part ≤ 16 r d + 88 r d²
  have hPoly : (∫ s in (0 : ℝ)..S, (4 * r + 6 * r * d + 8 * r * s)) ≤ 16 * r * d + 88 * r * d ^ 2 := by
    have h1 : (∫ s in (0 : ℝ)..S, (4 * r + 6 * r * d + 8 * r * s)) =
        (4 * r + 6 * r * d) * S + 4 * r * S ^ 2 := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => 4 * r + 6 * r * d)
        (g := fun s : ℝ => 8 * r * s)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [h1]
    have hS2 : S ^ 2 ≤ (4 * d) ^ 2 := pow_le_pow_left₀ hS0 hS4 2
    nlinarith [mul_nonneg hr0.le hd.le]
  -- Piece B: ∫_0^S log(1 + 5rd / |s - d|) ds ≤ 10 r d (1 - log r)
  have hDm : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / |s - d|)) ≤
      10 * r * d * (1 - Real.log r) := by
    have hsym := log_abs_shift_symmetric_core (c := d) h5rd (show 0 < 4 * d by positivity)
    have hsub : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / |s - d|)) ≤
        ∫ s in (d - 4 * d)..(d + 4 * d), Real.log (1 + 5 * r * d / |s - d|) :=
      intervalIntegral.integral_mono_interval (by linarith) hS0 (by linarith)
        (Filter.Eventually.of_forall fun x => Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
        hsym.1
    rw [hsym.2] at hsub
    have h2 := log_scaled_shift_integral_le hd hr0 hr1 (by positivity : (0 : ℝ) ≤ 4 * d) le_rfl
    linarith
  -- Piece C: ∫_0^S log(1 + 5rd / (s + d)) ds ≤ 20 r d
  have hDp1 : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (s + d))) ≤ 20 * r * d := by
    have hc : ContinuousOn (fun s : ℝ => Real.log (1 + 5 * r * d / (s + d))) (Icc 0 S) := by
      intro s hs
      have hsp : 0 < s + d := by linarith [hs.1]
      have harg : 0 < 1 + 5 * r * d / (s + d) := by positivity
      exact ((continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        hsp.ne')).log harg.ne').continuousWithinAt
    have hle : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (s + d))) ≤
        ∫ _ in (0 : ℝ)..S, (5 * r) := by
      apply intervalIntegral.integral_mono_on hS0 (hc.intervalIntegrable_of_Icc hS0)
        (continuous_const.intervalIntegrable _ _)
      intro s hs
      have hsp : 0 < s + d := by linarith [hs.1]
      have h1 : Real.log (1 + 5 * r * d / (s + d)) ≤ 5 * r * d / (s + d) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 5 * r * d / (s + d) by positivity)
        linarith
      have h2 : 5 * r * d / (s + d) ≤ 5 * r := by
        rw [div_le_iff₀ hsp]; nlinarith [hs.1]
      exact h1.trans h2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    nlinarith
  -- Piece D: ∫_0^S log(1 + 5rd / (2π - d - s)) ds ≤ 5 r d (1 - log r)
  have hDp2 : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))) ≤
      5 * r * d * (1 - Real.log r) := by
    have hcomp : (∫ s in (0 : ℝ)..S, Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))) =
        ∫ x in (2 * Real.pi - d - S)..(2 * Real.pi - d), Real.log (1 + 5 * r * d / x) := by
      have h := intervalIntegral.integral_comp_sub_left (fun x => Real.log (1 + 5 * r * d / x)) (2 * Real.pi - d)
        (a := (0 : ℝ)) (b := S)
      simpa only [sub_zero] using h
    rw [hcomp]
    have ha : 0 ≤ 2 * Real.pi - d - S := by linarith
    have hlog := log_shifted_antitone_integral_le hd hr0 hr1 ha hS0 hS4
    rw [show (2 * Real.pi - d - S) + S = 2 * Real.pi - d by ring] at hlog
    exact hlog
  -- Combine all four pieces
  have hPolyl : 16 * r * d + 88 * r * d ^ 2 ≤ (16 * r * d + 88 * r * d ^ 2) * (1 - Real.log r) :=
    le_mul_of_one_le_right (by positivity) hlog_ge1
  have hDp1l : 20 * r * d ≤ 20 * r * d * (1 - Real.log r) :=
    le_mul_of_one_le_right (by positivity) hlog_ge1
  linarith

/-- Normalized near-source `ΔW` scalar caps: `(86 + 88 d) / (4π) ≤ 29` and `4 * 29 = 116`. -/
theorem near_deltaW_normalized_cap {d : ℝ} (hdπ : d ≤ Real.pi) :
    (86 + 88 * d) / (4 * Real.pi) ≤ 29 := by
  rw [div_le_iff₀ (by positivity)]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  linarith

/-- Normalized near-source compensation integral cap (`≤ 20 r`). -/
theorem near_compensation_integral_cap {d r S : ℝ}
    (hd : 0 < d) (hdπ : d ≤ Real.pi) (hr : 0 ≤ r) (hS0 : 0 ≤ S) (hS4 : S ≤ 4 * d) :
    (1 / (4 * Real.pi * d ^ 2)) * (∫ s in (0 : ℝ)..S, s * (6 * r * d + 24 * r * d / s)) ≤ 20 * r := by
  have heq : EqOn (fun s : ℝ => s * (6 * r * d + 24 * r * d / s))
      (fun s : ℝ => 6 * r * d * s + 24 * r * d) (Ioc 0 S) := by
    intro s hs
    field_simp [hs.1.ne']
  have hint : (∫ s in (0 : ℝ)..S, s * (6 * r * d + 24 * r * d / s)) =
      ∫ s in (0 : ℝ)..S, (6 * r * d * s + 24 * r * d) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hS0]
    exact Filter.Eventually.of_forall heq
  rw [hint, intervalIntegral.integral_add (f := fun s : ℝ => 6 * r * d * s)
    (g := fun _ : ℝ => 24 * r * d)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have hS2 : S ^ 2 ≤ (4 * d) ^ 2 := pow_le_pow_left₀ hS0 hS4 2
  have hnum : 6 * r * d * ((S ^ 2 - 0 ^ 2) / 2) + S * (24 * r * d) ≤
      r * d ^ 2 * (48 * d + 96) := by
    nlinarith [mul_nonneg hr hd.le]
  have hdiv : (1 / (4 * Real.pi * d ^ 2)) * (r * d ^ 2 * (48 * d + 96)) =
      r * ((48 * d + 96) / (4 * Real.pi)) := by
    field_simp [hd.ne', Real.pi_pos.ne']; ring
  have hconst : (48 * d + 96) / (4 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    linarith
  calc
    (1 / (4 * Real.pi * d ^ 2)) * (6 * r * d * ((S ^ 2 - 0 ^ 2) / 2) + S * (24 * r * d))
        ≤ (1 / (4 * Real.pi * d ^ 2)) * (r * d ^ 2 * (48 * d + 96)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = r * ((48 * d + 96) / (4 * Real.pi)) := hdiv
    _ ≤ r * 20 := mul_le_mul_of_nonneg_left hconst hr
    _ = 20 * r := by ring

#print axioms near_deltaW_pointwise
#print axioms log_scaled_shift_integral_le
#print axioms log_shifted_antitone_integral_le
#print axioms near_deltaW_majorant_integral
#print axioms near_deltaW_normalized_cap
#print axioms near_compensation_integral_cap
end VortexM2
