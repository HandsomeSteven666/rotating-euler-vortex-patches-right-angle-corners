import VortexM2.NearDeltaWIntegral
import VortexM2.NearDensityModulus
import VortexM2.BoundaryBalance
import VortexM2.DerivativeSplit

open Set MeasureTheory
namespace VortexM2

/-! # Near-source boundary operator modulus (`thm:moduli` Steps 1–2, wide-cone `m = 2`)

This module proves the quantitative near-source (`0 < s < S := min(4d, π)`) bounds on:
1. Near `ΔW` multiplier (`≤ 29 r (1 - log r)`) and source (`≤ 116 r (1 - log r)`) integrals.
2. Near compensation `Δ(2 h(t) U)` source integral (`≤ 20 r`).
3. Near density `Δ(exp(-G))` multiplier (`≤ 65 r`) and source (`≤ 295 r`) integrals.
4. Combined near-source totals: multiplier `≤ 94 r (1 - log r)`, source `≤ 431 r (1 - log r)`,
   total `≤ 525 r (1 - log r)`.
-/

/-- Exact `cosh v - cos α` lower bound: `α² / 5 ≤ kernelN α v` for `|α| ≤ π`. -/
theorem kernelN_ge_sq_div_five {α v : ℝ} (hα : |α| ≤ Real.pi) :
    α ^ 2 / 5 ≤ kernelN α v := by
  have h1 := kernelN_angular_minorant (s := α) (y := v) hα
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hcoeff : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]
  nlinarith [sq_nonneg α]

/-- Elementary upper bound `cosh (8 / 5) ≤ 13 / 5`. -/
private theorem cosh_eight_fifths_le : Real.cosh (8 / 5 : ℝ) ≤ 13 / 5 := by
  rw [Real.cosh_eq]
  -- exp(8/5) = (exp(2/5))^4 ≤ (3/2)^4? 1.5^4 = 5.0625; wait: exp(-8/5) ≤ 1/4, (5.0625 + 0.25)/2 = 2.656 > 2.6.
  -- Use exp(4/5) ≤ 223/100 (since 4/5 ≤ 1, 7-term Taylor bound gives exp(4/5) ≤ 2.2256 < 2.23),
  -- then exp(8/5) = (exp(4/5))^2 ≤ (223/100)^2 = 4.9729, and exp(-8/5) ≤ 1/(1 + 8/5 + 32/25) = 25/97 < 0.26,
  -- so (4.9729 + 0.26)/2 = 2.616... tighten to 2226/1000: (2.226)^2 = 4.9551, exp(-8/5) ≤ 25/120 = 0.2084,
  -- (4.9551 + 0.2084)/2 = 2.5818 < 2.6!
  have h45 : Real.exp (4 / 5 : ℝ) ≤ 2226 / 1000 := by
    have hb := Real.exp_bound' (x := (4 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 8, (4 / 5 : ℝ) ^ i / i.factorial) +
        (4 / 5 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) ≤ 2226 / 1000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hb.trans (by simpa [Nat.succ_eq_add_one] using hnum)
  have h85 : Real.exp (8 / 5 : ℝ) ≤ (2226 / 1000 : ℝ) ^ 2 := by
    have heq : (8 / 5 : ℝ) = (4 / 5 : ℝ) + (4 / 5 : ℝ) := by norm_num
    rw [heq, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h45 2
  have hneg : Real.exp (-(8 / 5 : ℝ)) ≤ 21 / 100 := by
    rw [Real.exp_neg]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 8 / 5 by norm_num) 6
    have hlo : (100 / 21 : ℝ) ≤ ∑ i ∈ Finset.range 6, (8 / 5 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    have hge : (100 / 21 : ℝ) ≤ Real.exp (8 / 5 : ℝ) := hlo.trans hs
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 21) hge
    norm_num at hinv ⊢
    linarith
  linarith

/-- For `|u| ≤ 8 / 5`, `|Real.sinh u| ≤ (13 / 5) * |u|`. -/
private theorem abs_sinh_le_of_abs_le {u : ℝ} (hu : |u| ≤ 8 / 5) :
    |Real.sinh u| ≤ (13 / 5) * |u| := by
  have hlip : ∀ x ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ‖Real.cosh x‖ ≤ 13 / 5 := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x)]
    have hxabs : |x| ≤ 8 / 5 := abs_le.mpr hx
    have h1 : Real.cosh x = Real.cosh |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cosh_neg]
    rw [h1]
    have hmono : Real.cosh |x| ≤ Real.cosh (8 / 5) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (abs_nonneg x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5)]
      exact hxabs
    exact hmono.trans cosh_eight_fifths_le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sinh) (f' := Real.cosh) (s := Icc (-(8 / 5 : ℝ)) (8 / 5)) (C := 13 / 5)
    (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt) hlip (convex_Icc _ _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-(8 / 5 : ℝ)) (8 / 5)) (abs_le.mp hu)
  simpa [Real.sinh_zero, Real.norm_eq_abs] using hmv

/-- Upper bound `kernelN α v ≤ (1 / 2) * (13 / 5)² * v² + (1 / 2) * α²` for `|v| ≤ 16 / 5`. -/
theorem kernelN_le_quadratic_wide {α v : ℝ} (hv : |v| ≤ 16 / 5) :
    kernelN α v ≤ (1 / 2) * (13 / 5) ^ 2 * v ^ 2 + (1 / 2) * α ^ 2 := by
  have hid : kernelN α v = 2 * Real.sinh (v / 2) ^ 2 + 2 * Real.sin (α / 2) ^ 2 := by
    unfold kernelN
    have h1 : Real.cosh v = 1 + 2 * Real.sinh (v / 2) ^ 2 := by
      have := Real.cosh_two_mul (v / 2)
      have hsq := Real.cosh_sq (v / 2)
      rw [show 2 * (v / 2) = v by ring] at this
      linarith
    have h2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul (α / 2)
      have hsq := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      linarith
    linarith
  rw [hid]
  have hv2 : |v / 2| ≤ 8 / 5 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsh := abs_sinh_le_of_abs_le hv2
  have hsh_sq : Real.sinh (v / 2) ^ 2 ≤ ((13 / 5) * |v / 2|) ^ 2 := by
    rw [← sq_abs (Real.sinh (v / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsh 2
  have hsn_sq : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2)), ← sq_abs (α / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
  have hvv : |v / 2| ^ 2 = (v / 2) ^ 2 := sq_abs (v / 2)
  nlinarith [hvv]

/-- Wide-cone baseline `C_W` scalar check: `2 * (16 / 5) + 4 * log 15 + 4 * log 5 ≤ 26`. -/
private theorem wide_CW_le_26 : 2 * (16 / 5 : ℝ) + 4 * Real.log 15 + 4 * Real.log 5 ≤ 26 := by
  have hlog15 : Real.log 15 ≤ 271 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 271 / 100 by norm_num) 10
    have hnum : (15 : ℝ) ≤ ∑ i ∈ Finset.range 10, (271 / 100 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hnum.trans hs
  have hlog5 : Real.log 5 ≤ 161 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 161 / 100 by norm_num) 8
    have hnum : (5 : ℝ) ≤ ∑ i ∈ Finset.range 8, (161 / 100 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hnum.trans hs
  linarith

set_option maxHeartbeats 400000 in
/-- Pointwise bound on `|kernelW d t₀ s y₀|` in the near-source interval `0 < s < min(4d, π)`
for wide-cone baseline `0 ≤ t₀ ≤ min(2d, 16/5)`, `0 ≤ y₀ ≤ min(2s, 16/5)`. -/
theorem near_W0_pointwise_wide {d s t₀ y₀ : ℝ}
    (hd : 0 < d) (hdπ : d ≤ Real.pi)
    (hs0 : 0 < s) (hs4 : s ≤ 4 * d) (hsπ : s < Real.pi) (hmiss : s ≠ d)
    (ht0 : 0 ≤ t₀) (ht_cone : t₀ ≤ 2 * d) (ht_cap : t₀ ≤ 16 / 5)
    (hy0 : 0 ≤ y₀) (hy_cone : y₀ ≤ 2 * s) (hy_cap : y₀ ≤ 16 / 5) :
    let u := s / d
    let Ustar := 2 * Real.pi / d - 1
    |kernelW d t₀ s y₀| ≤
      26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u) := by
  intro u Ustar
  have hu_pos : 0 < u := div_pos hs0 hd
  have hu4 : u ≤ 4 := (div_le_iff₀ hd).mpr hs4
  have hdt_abs : |t₀ - y₀| ≤ 16 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdt_lin : |t₀ - y₀| ≤ 2 * (s + d) := abs_le.mpr ⟨by linarith, by linarith⟩
  -- Rewrite W₀ = 2 t₀ + 2 log(N/d²) - log(D₋/d²) - log(D₊/d²)
  have hN_pos : 0 < kernelN s y₀ := lt_of_lt_of_le (by positivity)
    (kernelN_ge_sq_div_five (by rw [abs_of_pos hs0]; exact hsπ.le))
  have hDm_pos : 0 < kernelDminus d t₀ s y₀ := by
    have hsd : |s - d| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : 0 < (s - d) ^ 2 / 5 := by
      have : s - d ≠ 0 := sub_ne_zero.mpr hmiss
      positivity
    exact lt_of_lt_of_le hsq (kernelN_ge_sq_div_five hsd)
  have hDp_pos : 0 < kernelDplus d t₀ s y₀ := by
    by_cases hsd : s + d ≤ Real.pi
    · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (s + d) ^ 2 / 5)
        (kernelN_ge_sq_div_five (by rw [abs_of_pos (by linarith)]; exact hsd))
    · have hper : kernelDplus d t₀ s y₀ = kernelN (2 * Real.pi - (s + d)) (t₀ - y₀) := by
        unfold kernelDplus kernelN
        have hcos : Real.cos (2 * Real.pi - (s + d)) = Real.cos (s + d) := by
          rw [Real.cos_two_pi_sub]
        rw [hcos]
      rw [hper]
      have hpos : 0 < 2 * Real.pi - (s + d) := by linarith
      have hle : 2 * Real.pi - (s + d) ≤ Real.pi := by linarith
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 * Real.pi - (s + d)) ^ 2 / 5)
        (kernelN_ge_sq_div_five (by rw [abs_of_pos hpos]; exact hle))
  have hd2_pos : 0 < d ^ 2 := by positivity
  have hW_eq : kernelW d t₀ s y₀ = 2 * t₀ + 2 * Real.log (kernelN s y₀ / d ^ 2) -
      Real.log (kernelDminus d t₀ s y₀ / d ^ 2) - Real.log (kernelDplus d t₀ s y₀ / d ^ 2) := by
    unfold kernelW
    rw [Real.log_div hN_pos.ne' hd2_pos.ne', Real.log_div hDm_pos.ne' hd2_pos.ne',
      Real.log_div hDp_pos.ne' hd2_pos.ne']
    ring
  -- Term 1: |2 t₀| ≤ 2 * (16/5)
  have hT1 : |2 * t₀| ≤ 2 * (16 / 5 : ℝ) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  -- Term 2: |2 log(N/d²)| ≤ 2 log 15 + 4 |log u|
  have hT2 : |2 * Real.log (kernelN s y₀ / d ^ 2)| ≤ 2 * Real.log 15 + 4 * |Real.log u| := by
    have hN_hi : kernelN s y₀ ≤ 15 * s ^ 2 := by
      have h1 := kernelN_le_quadratic_wide (α := s) (v := y₀) (by rw [abs_of_nonneg hy0]; exact hy_cap)
      have h2 : y₀ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hy0 hy_cone 2
      nlinarith
    have hN_lo : s ^ 2 / 5 ≤ kernelN s y₀ := kernelN_ge_sq_div_five (by rw [abs_of_pos hs0]; exact hsπ.le)
    have hdiv_hi : kernelN s y₀ / d ^ 2 ≤ 15 * u ^ 2 := by
      have heq : 15 * s ^ 2 / d ^ 2 = 15 * u ^ 2 := by dsimp only [u]; field_simp [hd.ne']
      rw [← heq]; exact div_le_div_of_nonneg_right hN_hi hd2_pos.le
    have hdiv_lo : u ^ 2 / 5 ≤ kernelN s y₀ / d ^ 2 := by
      have heq : s ^ 2 / 5 / d ^ 2 = u ^ 2 / 5 := by dsimp only [u]; field_simp [hd.ne']; ring
      rw [← heq]; exact div_le_div_of_nonneg_right hN_lo hd2_pos.le
    have hlog_hi : Real.log (kernelN s y₀ / d ^ 2) ≤ Real.log 15 + 2 * |Real.log u| := by
      have h1 := Real.log_le_log (div_pos hN_pos hd2_pos) hdiv_hi
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      push_cast at h1
      linarith [le_abs_self (Real.log u)]
    have hlog_lo : -(Real.log 15 + 2 * |Real.log u|) ≤ Real.log (kernelN s y₀ / d ^ 2) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < u ^ 2 / 5) hdiv_lo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
      push_cast at h1
      have h515 : Real.log 5 ≤ Real.log 15 := Real.log_le_log (by norm_num) (by norm_num)
      linarith [neg_abs_le (Real.log u)]
    have habs : |Real.log (kernelN s y₀ / d ^ 2)| ≤ Real.log 15 + 2 * |Real.log u| :=
      abs_le.mpr ⟨hlog_lo, hlog_hi⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Common upper bound for D₋ / d² and D₊ / d²: ≤ 15 * 5²
  have hD_hi_common : ∀ α : ℝ, |α| ≤ s + d → kernelN α (t₀ - y₀) / d ^ 2 ≤ 15 * 5 ^ 2 := by
    intro α hα
    have h1 := kernelN_le_quadratic_wide (α := α) (v := t₀ - y₀) hdt_abs
    have hv2 : (t₀ - y₀) ^ 2 ≤ (2 * (s + d)) ^ 2 := by
      rw [← sq_abs (t₀ - y₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdt_lin 2
    have hα2 : α ^ 2 ≤ (s + d) ^ 2 := by
      rw [← sq_abs α]
      exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    have h2 : kernelN α (t₀ - y₀) ≤ 15 * (s + d) ^ 2 := by nlinarith
    have hsd5 : s + d ≤ 5 * d := by linarith
    have hsd5_sq : (s + d) ^ 2 ≤ (5 * d) ^ 2 := pow_le_pow_left₀ (by linarith) hsd5 2
    have h3 : kernelN α (t₀ - y₀) ≤ 15 * 5 ^ 2 * d ^ 2 := by nlinarith
    exact (div_le_iff₀ hd2_pos).mpr h3
  -- Term 3: |log(D₋/d²)| ≤ log 15 + 2 log 5 + 2 logNegPos (u - 1)
  have hT3 : |Real.log (kernelDminus d t₀ s y₀ / d ^ 2)| ≤
      Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (u - 1) := by
    have hhi : Real.log (kernelDminus d t₀ s y₀ / d ^ 2) ≤ Real.log 15 + 2 * Real.log 5 := by
      have h1 := Real.log_le_log (div_pos hDm_pos hd2_pos)
        (hD_hi_common (s - d) (abs_le.mpr ⟨by linarith, by linarith⟩))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      push_cast at h1; exact h1
    have hlo : -(Real.log 5 + 2 * logNegPos (u - 1)) ≤ Real.log (kernelDminus d t₀ s y₀ / d ^ 2) := by
      have hsd : |s - d| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 := kernelN_ge_sq_div_five (α := s - d) (v := t₀ - y₀) hsd
      have hdiv : (u - 1) ^ 2 / 5 ≤ kernelDminus d t₀ s y₀ / d ^ 2 := by
        have heq : (s - d) ^ 2 / 5 / d ^ 2 = (u - 1) ^ 2 / 5 := by
          dsimp only [u]; rw [div_sub_one hd.ne', div_pow, div_div, div_div, mul_comm (5 : ℝ)]
        rw [← heq]; exact div_le_div_of_nonneg_right h1 hd2_pos.le
      have hu1_ne : u - 1 ≠ 0 := by
        intro heq; apply hmiss; dsimp only [u] at heq
        have := (div_eq_iff hd.ne').mp (sub_eq_zero.mp heq); linarith
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (u - 1) ^ 2 / 5) hdiv
      rw [Real.log_div (by positivity) (by norm_num), ← sq_abs (u - 1), Real.log_pow] at hlog
      push_cast at hlog
      have hln : -Real.log |u - 1| ≤ logNegPos (u - 1) := le_max_left _ _
      linarith
    have hln_nn : 0 ≤ logNegPos (u - 1) := le_max_right _ _
    have hl15_nn : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    have hl5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Term 4: |log(D₊/d²)| ≤ log 15 + 2 log 5 + 2 logNegPos (Ustar - u)
  have hT4 : |Real.log (kernelDplus d t₀ s y₀ / d ^ 2)| ≤
      Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (Ustar - u) := by
    have hhi : Real.log (kernelDplus d t₀ s y₀ / d ^ 2) ≤ Real.log 15 + 2 * Real.log 5 := by
      have h1 := Real.log_le_log (div_pos hDp_pos hd2_pos)
        (hD_hi_common (s + d) (by rw [abs_of_pos (by linarith)]))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      push_cast at h1; exact h1
    have hlo : -(Real.log 5 + 2 * logNegPos (Ustar - u)) ≤ Real.log (kernelDplus d t₀ s y₀ / d ^ 2) := by
      have hln_nn : 0 ≤ logNegPos (Ustar - u) := le_max_right _ _
      by_cases hsd : s + d ≤ Real.pi
      · have h1 := kernelN_ge_sq_div_five (α := s + d) (v := t₀ - y₀)
          (by rw [abs_of_pos (by linarith)]; exact hsd)
        have hdiv : (1 : ℝ) / 5 ≤ kernelDplus d t₀ s y₀ / d ^ 2 := by
          have hsq : d ^ 2 ≤ (s + d) ^ 2 := pow_le_pow_left₀ hd.le (by linarith) 2
          have h2 : d ^ 2 / 5 ≤ kernelDplus d t₀ s y₀ := le_trans (by linarith) h1
          have heq : d ^ 2 / 5 / d ^ 2 = 1 / 5 := by field_simp [hd.ne']; ring
          rw [← heq]; exact div_le_div_of_nonneg_right h2 hd2_pos.le
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 5) hdiv
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at hlog
        linarith
      · have hper : kernelDplus d t₀ s y₀ = kernelN (2 * Real.pi - (s + d)) (t₀ - y₀) := by
          unfold kernelDplus kernelN
          rw [Real.cos_two_pi_sub]
        have hpos : 0 < 2 * Real.pi - (s + d) := by linarith
        have hle : 2 * Real.pi - (s + d) ≤ Real.pi := by linarith
        have h1 := kernelN_ge_sq_div_five (α := 2 * Real.pi - (s + d)) (v := t₀ - y₀)
          (by rw [abs_of_pos hpos]; exact hle)
        rw [← hper] at h1
        have hdiv : (Ustar - u) ^ 2 / 5 ≤ kernelDplus d t₀ s y₀ / d ^ 2 := by
          have heq : (2 * Real.pi - (s + d)) ^ 2 / 5 / d ^ 2 = (Ustar - u) ^ 2 / 5 := by
            dsimp only [Ustar, u]; field_simp [hd.ne']; ring
          rw [← heq]; exact div_le_div_of_nonneg_right h1 hd2_pos.le
        have hUu_pos : 0 < Ustar - u := by
          have : Ustar - u = (2 * Real.pi - (s + d)) / d := by
            dsimp only [Ustar, u]; field_simp [hd.ne']; ring
          rw [this]; exact div_pos hpos hd
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (Ustar - u) ^ 2 / 5) hdiv
        rw [Real.log_div (by positivity) (by norm_num), ← sq_abs (Ustar - u), Real.log_pow] at hlog
        push_cast at hlog
        have hln : -Real.log |Ustar - u| ≤ logNegPos (Ustar - u) := le_max_left _ _
        linarith
    have hln_nn : 0 ≤ logNegPos (Ustar - u) := le_max_right _ _
    have hl15_nn : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    have hl5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Combine all 4 terms
  have htri : |kernelW d t₀ s y₀| ≤
      |2 * t₀| + |2 * Real.log (kernelN s y₀ / d ^ 2)| +
      |Real.log (kernelDminus d t₀ s y₀ / d ^ 2)| + |Real.log (kernelDplus d t₀ s y₀ / d ^ 2)| := by
    rw [hW_eq]
    have h1 := abs_sub (2 * t₀ + 2 * Real.log (kernelN s y₀ / d ^ 2) -
      Real.log (kernelDminus d t₀ s y₀ / d ^ 2)) (Real.log (kernelDplus d t₀ s y₀ / d ^ 2))
    have h2 := abs_sub (2 * t₀ + 2 * Real.log (kernelN s y₀ / d ^ 2))
      (Real.log (kernelDminus d t₀ s y₀ / d ^ 2))
    have h3 := abs_add_le (2 * t₀) (2 * Real.log (kernelN s y₀ / d ^ 2))
    linarith
  have hcw := wide_CW_le_26
  have hsum : |2 * t₀| + |2 * Real.log (kernelN s y₀ / d ^ 2)| +
      |Real.log (kernelDminus d t₀ s y₀ / d ^ 2)| + |Real.log (kernelDplus d t₀ s y₀ / d ^ 2)| ≤
      2 * (16 / 5 : ℝ) + (2 * Real.log 15 + 4 * |Real.log u|) +
      (Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (u - 1)) +
      (Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (Ustar - u)) :=
    add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
  have hbound : 2 * (16 / 5 : ℝ) + (2 * Real.log 15 + 4 * |Real.log u|) +
      (Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (u - 1)) +
      (Real.log 15 + 2 * Real.log 5 + 2 * logNegPos (Ustar - u)) ≤
      26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u) := by
    linarith [hcw]
  exact htri.trans (hsum.trans hbound)

/-- `logNegPos` is `IntervalIntegrable` on every interval `[a, b]` since `0 ≤ logNegPos w ≤ |log w|`. -/
theorem logNegPos_intervalIntegrable (a b : ℝ) : IntervalIntegrable logNegPos volume a b := by
  have hm : Measurable logNegPos :=
    ((Real.measurable_log.comp continuous_abs.measurable).neg).max measurable_const
  refine (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).abs.mono_fun'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  unfold logNegPos
  rw [Real.log_abs]
  exact max_le (neg_le_abs _) (abs_nonneg _)

/-- Shifted `logNegPos` moment bounds on `[0, A]` (`0 ≤ A ≤ 4`) for `u - 1` and `U_* - u`. -/
private theorem logNegPos_shift_moments {A Ustar : ℝ}
    (hA0 : 0 ≤ A) (hA4 : A ≤ 4) (hUA : A ≤ Ustar) :
    (∫ u in (0 : ℝ)..A, 2 * u * logNegPos (u - 1)) ≤ 8 ∧
    (∫ u in (0 : ℝ)..A, 2 * u ^ 2 * logNegPos (u - 1)) ≤ 16 ∧
    (∫ u in (0 : ℝ)..A, 2 * u * logNegPos (Ustar - u)) ≤ 8 ∧
    (∫ u in (0 : ℝ)..A, 2 * u ^ 2 * logNegPos (Ustar - u)) ≤ 32 := by
  have hln_int_pos : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (∫ w in a..b, logNegPos w) ≤ 1 := by
    intro a b ha hab
    have hI_ge1 : ∀ c d : ℝ, 1 ≤ c → c ≤ d → (∫ w in c..d, logNegPos w) = 0 := by
      intro c d hc hcd
      have hz : EqOn logNegPos (fun _ => (0 : ℝ)) (uIoc c d) := by
        intro w hw
        rw [uIoc_of_le hcd] at hw
        unfold logNegPos
        rw [abs_of_pos (by linarith [hw.1]), max_eq_right]
        linarith [Real.log_nonneg (by linarith [hw.1] : 1 ≤ w)]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hz),
        intervalIntegral.integral_zero]
    by_cases hb1 : b ≤ 1
    · have hnn1 : 0 ≤ ∫ w in (0 : ℝ)..a, logNegPos w :=
        intervalIntegral.integral_nonneg ha fun _ _ => le_max_right _ _
      have hnn2 : 0 ≤ ∫ w in b..1, logNegPos w :=
        intervalIntegral.integral_nonneg hb1 fun _ _ => le_max_right _ _
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (logNegPos_intervalIntegrable 0 a) (logNegPos_intervalIntegrable a b)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (logNegPos_intervalIntegrable 0 b) (logNegPos_intervalIntegrable b 1)
      linarith [integral_logNegPos_unit]
    · push_neg at hb1
      by_cases ha1 : 1 ≤ a
      · rw [hI_ge1 a b ha1 hab]; norm_num
      · push_neg at ha1
        have hnn : 0 ≤ ∫ w in (0 : ℝ)..a, logNegPos w :=
          intervalIntegral.integral_nonneg ha fun _ _ => le_max_right _ _
        have hadd0 := intervalIntegral.integral_add_adjacent_intervals
          (logNegPos_intervalIntegrable 0 a) (logNegPos_intervalIntegrable a 1)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (logNegPos_intervalIntegrable a 1) (logNegPos_intervalIntegrable 1 b)
        rw [hI_ge1 1 b le_rfl hb1.le] at hadd
        linarith [integral_logNegPos_unit]
  have hln_even : ∀ w : ℝ, logNegPos (-w) = logNegPos w := fun w => by
    unfold logNegPos; rw [abs_neg]
  have hsupp_u1 : ∀ u ∈ Icc (0 : ℝ) A, 2 * u * logNegPos (u - 1) ≤ 4 * logNegPos (u - 1) ∧
      2 * u ^ 2 * logNegPos (u - 1) ≤ 8 * logNegPos (u - 1) := by
    intro u hu
    by_cases hu2 : u ≤ 2
    · have hln : 0 ≤ logNegPos (u - 1) := le_max_right _ _
      have hu2sq : u ^ 2 ≤ 4 := by nlinarith [hu.1]
      exact ⟨by nlinarith [hu.1], by nlinarith⟩
    · push_neg at hu2
      have hz : logNegPos (u - 1) = 0 := by
        unfold logNegPos
        rw [abs_of_pos (by linarith), max_eq_right]
        linarith [Real.log_nonneg (by linarith : 1 ≤ u - 1)]
      simp [hz]
  have hI_u1_int : IntervalIntegrable (fun u => logNegPos (u - 1)) volume 0 A := by
    simpa [sub_add_cancel] using (logNegPos_intervalIntegrable (0 - 1) (A - 1)).comp_sub_right 1
  have hI_u1_val : (∫ u in (0 : ℝ)..A, logNegPos (u - 1)) ≤ 2 := by
    have hcomp_eq : (∫ u in (0 : ℝ)..A, logNegPos (u - 1)) = ∫ w in (-1 : ℝ)..(A - 1), logNegPos w := by
      simp [intervalIntegral.integral_comp_sub_right]
    have hI_neg_val : (∫ w in (-1 : ℝ)..0, logNegPos w) = 1 := by
      have h := intervalIntegral.integral_comp_neg logNegPos (a := (-1 : ℝ)) (b := 0)
      simpa [hln_even, integral_logNegPos_unit] using h
    rw [hcomp_eq]
    by_cases hA1 : A ≤ 1
    · have hnn : 0 ≤ ∫ w in (A - 1)..0, logNegPos w :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => le_max_right _ _
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (logNegPos_intervalIntegrable (-1) (A - 1)) (logNegPos_intervalIntegrable (A - 1) 0)
      linarith
    · push_neg at hA1
      have hpos := hln_int_pos le_rfl (by linarith : (0 : ℝ) ≤ A - 1)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (logNegPos_intervalIntegrable (-1) 0) (logNegPos_intervalIntegrable 0 (A - 1))
      linarith
  have hI_Uu_int : IntervalIntegrable (fun u => logNegPos (Ustar - u)) volume 0 A := by
    simpa [sub_sub_cancel] using ((logNegPos_intervalIntegrable (Ustar - A) (Ustar - 0)).comp_sub_left Ustar).symm
  have hI_Uu_val : (∫ u in (0 : ℝ)..A, logNegPos (Ustar - u)) ≤ 1 := by
    have hvp := hln_int_pos (by linarith : 0 ≤ Ustar - A) (by linarith : Ustar - A ≤ Ustar)
    have hcomp := intervalIntegral.integral_comp_sub_left logNegPos Ustar (a := (0 : ℝ)) (b := A)
    simp only [sub_zero] at hcomp
    exact hcomp.le.trans hvp
  have hM1 : (∫ u in (0 : ℝ)..A, 2 * u * logNegPos (u - 1)) ≤ 8 := by
    have hI : IntervalIntegrable (fun u => 2 * u * logNegPos (u - 1)) volume 0 A :=
      hI_u1_int.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
    have hle := intervalIntegral.integral_mono_on hA0 hI (hI_u1_int.const_mul 4)
      (fun u hu => (hsupp_u1 u hu).1)
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hI_u1_val (by norm_num)).trans (by norm_num))
  have hM2 : (∫ u in (0 : ℝ)..A, 2 * u ^ 2 * logNegPos (u - 1)) ≤ 16 := by
    have hI : IntervalIntegrable (fun u => 2 * u ^ 2 * logNegPos (u - 1)) volume 0 A :=
      hI_u1_int.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn
    have hle := intervalIntegral.integral_mono_on hA0 hI (hI_u1_int.const_mul 8)
      (fun u hu => (hsupp_u1 u hu).2)
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hI_u1_val (by norm_num)).trans (by norm_num))
  have hM3 : (∫ u in (0 : ℝ)..A, 2 * u * logNegPos (Ustar - u)) ≤ 8 := by
    have hI : IntervalIntegrable (fun u => 2 * u * logNegPos (Ustar - u)) volume 0 A :=
      hI_Uu_int.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
    have hle := intervalIntegral.integral_mono_on hA0 hI (hI_Uu_int.const_mul 8) fun u hu => by
      have hln : 0 ≤ logNegPos (Ustar - u) := le_max_right _ _
      exact mul_le_mul_of_nonneg_right (by linarith [hu.2, hA4]) hln
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hI_Uu_val (by norm_num)).trans (by norm_num))
  have hM4 : (∫ u in (0 : ℝ)..A, 2 * u ^ 2 * logNegPos (Ustar - u)) ≤ 32 := by
    have hI : IntervalIntegrable (fun u => 2 * u ^ 2 * logNegPos (Ustar - u)) volume 0 A :=
      hI_Uu_int.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn
    have hle := intervalIntegral.integral_mono_on hA0 hI (hI_Uu_int.const_mul 32) fun u hu => by
      have hln : 0 ≤ logNegPos (Ustar - u) := le_max_right _ _
      have hu4 : u ≤ 4 := hu.2.trans hA4
      have husq : u ^ 2 ≤ 16 := by nlinarith only [hu.1, hu4]
      exact mul_le_mul_of_nonneg_right (by linarith only [husq]) hln
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hI_Uu_val (by norm_num)).trans (by norm_num))
  exact ⟨hM1, hM2, hM3, hM4⟩

/-- Wide-cone near-source density majorant moments on `[0, S/d]` (`S = min(4d, π)`):
- `∫_0^{S/d} u * (26 + 4|log u| + 2 logNegPos(u-1) + 2 logNegPos(U_*-u)) du ≤ 260`
- `∫_0^{S/d} u² * (26 + 4|log u| + 2 logNegPos(u-1) + 2 logNegPos(U_*-u)) du ≤ 700`. -/
theorem near_density_majorant_moments {d S : ℝ}
    (hd : 0 < d) (hdπ : d ≤ Real.pi) (hS0 : 0 ≤ S) (hS4 : S ≤ 4 * d) (hSπ : S ≤ Real.pi) :
    let A := S / d
    let Ustar := 2 * Real.pi / d - 1
    (∫ u in (0 : ℝ)..A, u * (26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u))) ≤ 260 ∧
    (∫ u in (0 : ℝ)..A, u ^ 2 * (26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u))) ≤ 700 := by
  intro A Ustar
  have hA0 : 0 ≤ A := div_nonneg hS0 hd.le
  have hA4 : A ≤ 4 := (div_le_iff₀ hd).mpr hS4
  have hUA : A ≤ Ustar := by
    dsimp only [A, Ustar]
    rw [le_sub_iff_add_le, div_add_one hd.ne']
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  obtain ⟨hM1, hM2, hM3, hM4⟩ := logNegPos_shift_moments hA0 hA4 hUA
  -- First moment pieces
  have hI_u1 : IntervalIntegrable (fun u : ℝ => u * 26) volume 0 A :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hI_ulog4 : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume 0 4 := by
    have hlog := intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 4)
    exact hlog.abs.continuousOn_mul continuous_id.continuousOn
  have hI_ulogA : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume 0 A :=
    hI_ulog4.mono_set (uIcc_subset_uIcc (by simp) (by simp [hA0, hA4]))
  have hI_u2log4 : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume 0 4 := by
    have hlog := intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 4)
    exact hlog.abs.continuousOn_mul (continuous_pow 2).continuousOn
  have hI_u2logA : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume 0 A :=
    hI_u2log4.mono_set (uIcc_subset_uIcc (by simp) (by simp [hA0, hA4]))
  have hulog_le : (∫ u in (0 : ℝ)..A, 4 * (u * |Real.log u|)) ≤ 32 * Real.log 4 - 13 := by
    rw [intervalIntegral.integral_const_mul]
    have hle : (∫ u in (0 : ℝ)..A, u * |Real.log u|) ≤ ∫ u in (0 : ℝ)..4, u * |Real.log u| := by
      have hrest : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume A 4 :=
        hI_ulog4.mono_set (uIcc_subset_uIcc (by simp [hA0, hA4]) (by simp))
      have hnn : 0 ≤ ∫ u in A..4, u * |Real.log u| :=
        intervalIntegral.integral_nonneg hA4 fun u hu => mul_nonneg (by linarith [hu.1]) (abs_nonneg _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hI_ulogA hrest
      linarith only [hnn, hadd]
    have hlm := log_moment_u_abs_log_bound
    linarith only [hle, hlm]
  have hu2log_le : (∫ u in (0 : ℝ)..A, 4 * (u ^ 2 * |Real.log u|)) ≤ 256 / 3 * Real.log 4 - 243 / 9 := by
    rw [intervalIntegral.integral_const_mul]
    have hle : (∫ u in (0 : ℝ)..A, u ^ 2 * |Real.log u|) ≤ ∫ u in (0 : ℝ)..4, u ^ 2 * |Real.log u| := by
      have hrest : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume A 4 :=
        hI_u2log4.mono_set (uIcc_subset_uIcc (by simp [hA0, hA4]) (by simp))
      have hnn : 0 ≤ ∫ u in A..4, u ^ 2 * |Real.log u| :=
        intervalIntegral.integral_nonneg hA4 fun u _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hI_u2logA hrest
      linarith only [hnn, hadd]
    have hlm := log_moment_u2_abs_log_bound
    linarith only [hle, hlm]
  have hconst1 : (∫ u in (0 : ℝ)..A, 26 * u) ≤ 26 * 8 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    have hA2 : A ^ 2 ≤ 16 := by nlinarith only [hA0, hA4]
    linarith only [hA2]
  have hconst2 : (∫ u in (0 : ℝ)..A, 26 * u ^ 2) ≤ 26 * (64 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hA3 : A ^ 3 ≤ 64 := by nlinarith only [hA0, hA4, sq_nonneg A]
    norm_num
    linarith only [hA3]
  -- Integrability of the two logNegPos pieces via `logNegPos_intervalIntegrable`
  have hI_l1_base : IntervalIntegrable (fun u => logNegPos (u - 1)) volume 0 A := by
    simpa [sub_add_cancel] using (logNegPos_intervalIntegrable (0 - 1) (A - 1)).comp_sub_right 1
  have hI_l2_base : IntervalIntegrable (fun u => logNegPos (Ustar - u)) volume 0 A := by
    simpa [sub_sub_cancel] using ((logNegPos_intervalIntegrable (Ustar - A) (Ustar - 0)).comp_sub_left Ustar).symm
  obtain ⟨hcap1, hcap2, _, _⟩ := near_density_wide_scalar_caps
  constructor
  · have heq : (fun u : ℝ => u * (26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u))) =
        fun u => ((26 * u + 4 * (u * |Real.log u|)) + 2 * u * logNegPos (u - 1)) + 2 * u * logNegPos (Ustar - u) := by
      ext u; ring
    rw [heq]
    have i1 : IntervalIntegrable (fun u : ℝ => 26 * u) volume 0 A :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => 4 * (u * |Real.log u|)) volume 0 A := hI_ulogA.const_mul 4
    have i3 : IntervalIntegrable (fun u : ℝ => 2 * u * logNegPos (u - 1)) volume 0 A :=
      hI_l1_base.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
    have i4 : IntervalIntegrable (fun u : ℝ => 2 * u * logNegPos (Ustar - u)) volume 0 A :=
      hI_l2_base.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
    exact (add_le_add (add_le_add (add_le_add hconst1 hulog_le) hM1) hM3).trans hcap1
  · have heq : (fun u : ℝ => u ^ 2 * (26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u))) =
        fun u => ((26 * u ^ 2 + 4 * (u ^ 2 * |Real.log u|)) + 2 * u ^ 2 * logNegPos (u - 1)) +
          2 * u ^ 2 * logNegPos (Ustar - u) := by
      ext u; ring
    rw [heq]
    have i1 : IntervalIntegrable (fun u : ℝ => 26 * u ^ 2) volume 0 A :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => 4 * (u ^ 2 * |Real.log u|)) volume 0 A := hI_u2logA.const_mul 4
    have i3 : IntervalIntegrable (fun u : ℝ => 2 * u ^ 2 * logNegPos (u - 1)) volume 0 A :=
      hI_l1_base.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn
    have i4 : IntervalIntegrable (fun u : ℝ => 2 * u ^ 2 * logNegPos (Ustar - u)) volume 0 A :=
      hI_l2_base.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
    exact (add_le_add (add_le_add (add_le_add hconst2 hu2log_le) hM2) hM4).trans hcap2

/-- Wide-cone near-source baseline compensation second moment:
`∫_0^{S/d} u² * (2 * correctionH t₀ * (3 + 2 / (d * u))) du ≤ 192` when `0 ≤ t₀ ≤ 2 d`. -/
theorem near_compensation_baseline_moment {d S t₀ : ℝ}
    (hd : 0 < d) (hS0 : 0 ≤ S) (hS4 : S ≤ 4 * d) (ht0 : 0 ≤ t₀) (ht_cone : t₀ ≤ 2 * d) :
    (∫ u in (0 : ℝ)..(S / d), u ^ 2 * (2 * correctionH t₀ * (3 + 2 / (d * u)))) ≤ 192 := by
  have hA0 : 0 ≤ S / d := div_nonneg hS0 hd.le
  have hA4 : S / d ≤ 4 := (div_le_iff₀ hd).mpr hS4
  have hh0 : 0 ≤ correctionH t₀ := by
    unfold correctionH
    have : Real.exp (-t₀) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hh1 : correctionH t₀ ≤ 1 := by
    unfold correctionH; linarith [Real.exp_pos (-t₀)]
  have hht : correctionH t₀ ≤ t₀ := by
    unfold correctionH
    have : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    linarith
  have heq : EqOn (fun u : ℝ => u ^ 2 * (2 * correctionH t₀ * (3 + 2 / (d * u))))
      (fun u => 6 * correctionH t₀ * u ^ 2 + (4 * correctionH t₀ / d) * u) (Ioc 0 (S / d)) := by
    intro u hu
    field_simp [hd.ne', hu.1.ne']
    ring
  rw [intervalIntegral.integral_congr_ae (by rw [uIoc_of_le hA0]; exact Filter.Eventually.of_forall heq)]
  rw [intervalIntegral.integral_add
    (f := fun u : ℝ => 6 * correctionH t₀ * u ^ 2)
    (g := fun u : ℝ => 4 * correctionH t₀ / d * u)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const_mul, integral_id]
  have hA2 : (S / d) ^ 2 ≤ 16 := by nlinarith
  have hA3 : (S / d) ^ 3 ≤ 64 := by nlinarith [sq_nonneg (S / d)]
  have hhd : correctionH t₀ / d ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have h1 : 6 * correctionH t₀ * ((S / d) ^ 3 / 3) ≤ 128 := by
    have h3nn : 0 ≤ (S / d) ^ 3 := pow_nonneg hA0 3
    nlinarith
  have h2 : 4 * correctionH t₀ / d * ((S / d) ^ 2 / 2) ≤ 64 := by
    have hdn : 0 ≤ correctionH t₀ / d := div_nonneg hh0 hd.le
    have h2nn : 0 ≤ (S / d) ^ 2 := sq_nonneg (S / d)
    have heq : 4 * correctionH t₀ / d * ((S / d) ^ 2 / 2) = 2 * (correctionH t₀ / d) * (S / d) ^ 2 := by ring
    rw [heq]
    nlinarith
  norm_num
  linarith

/-- Elementary Lipschitz bound `|exp(-a) - exp(-b)| ≤ |a - b|` for `0 ≤ a, b`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hlip : ∀ x ∈ Icc (min a b) (max a b), ‖-Real.exp (-x)‖ ≤ 1 := by
    intro x hx
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [le_min ha hb, hx.1])
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => Real.exp (-x)) (f' := fun x => -Real.exp (-x))
    (s := Icc (min a b) (max a b)) (C := 1)
    (fun x _ => by simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).hasDerivWithinAt)
    hlip (convex_Icc _ _)
    ⟨min_le_right a b, le_max_right a b⟩ ⟨min_le_left a b, le_max_left a b⟩
  simpa [Real.norm_eq_abs] using hmv

/-- Complete near-source (`0 < s < S := min(4d, π)`) integral bounds for wide-cone `thm:moduli`
(Steps 1–2):
- Near `ΔW` multiplier: `≤ 29 r (1 - log r)`
- Near `ΔK` source: `≤ 136 r (1 - log r)` (`116 + 20`)
- Near density multiplier: `≤ 65 r`
- Near density source: `≤ 295 r`. -/
theorem near_boundary_integrals_wide {G₀ G₁ : ℝ → ℝ} {d r : ℝ}
    (hG₀ : Measurable G₀) (hG₁ : Measurable G₁)
    (hd : 0 < d) (hdπ : d ≤ Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (h0_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₀ s)
    (h0_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 2 * s)
    (h0_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 16 / 5)
    (h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s)
    (hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ r * s) :
    let S := min (4 * d) Real.pi
    let L := endpointWeight d
    (1 / (4 * Real.pi * d * L)) *
      (∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
      29 * r * (1 - Real.log r) ∧
    (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (0 : ℝ)..S, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      (116 + 20) * r * (1 - Real.log r) ∧
    (1 / (4 * Real.pi * d * L)) *
      (∫ s in (0 : ℝ)..S, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
      65 * r ∧
    (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (0 : ℝ)..S, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      295 * r := by
  intro S L
  have hS0 : 0 ≤ S := le_min (by positivity) Real.pi_pos.le
  have hS4 : S ≤ 4 * d := min_le_left _ _
  have hSπ : S ≤ Real.pi := min_le_right _ _
  have hL : 1 ≤ L := endpointWeight_ge_one ⟨d, hd.le, hdπ⟩ hd
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog_ge1 : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  have hd_mem : d ∈ Ioc (0 : ℝ) Real.pi := ⟨hd, hdπ⟩
  have hdt : |G₁ d - G₀ d| ≤ r * d := hdiff d hd_mem
  have ht0_nn : 0 ≤ G₀ d := h0_nn d hd_mem
  have ht0_cone : G₀ d ≤ 2 * d := h0_cone d hd_mem
  have ht0_cap : G₀ d ≤ 16 / 5 := h0_cap d hd_mem
  have ht1_nn : 0 ≤ G₁ d := h1_nn d hd_mem
  -- Almost everywhere s ∈ (0, S) satisfies s ≠ d and s < π
  have hae_miss : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) S → s ≠ d ∧ s < Real.pi := by
    have h1 : ∀ᵐ s ∂volume, s ≠ d := by rw [ae_iff]; simp [measure_singleton]
    have h2 : ∀ᵐ s ∂volume, s ≠ Real.pi := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [h1, h2] with s hs1 hs2 hs
    exact ⟨hs1, lt_of_le_of_ne (hs.2.trans hSπ) hs2⟩
  -- Shared integrability of ΔW majorant on 0..S
  let M_dW : ℝ → ℝ := fun s =>
    (4 * r + 6 * r * d + 8 * r * s) +
    2 * Real.log (1 + 5 * r * d / |s - d|) +
    2 * Real.log (1 + 5 * r * d / (s + d)) +
    2 * Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))
  have hI_poly : IntervalIntegrable (fun s : ℝ => 4 * r + 6 * r * d + 8 * r * s) volume 0 S :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hI_dm : IntervalIntegrable (fun s : ℝ => Real.log (1 + 5 * r * d / |s - d|)) volume 0 S := by
    have hm : Measurable (fun s : ℝ => Real.log (1 + 5 * r * d / |s - d|)) :=
      Real.measurable_log.comp (measurable_const.add (measurable_const.div (continuous_abs.measurable.comp (measurable_id.sub measurable_const))))
    have hdom : IntervalIntegrable (fun s : ℝ => Real.log (5 * r * d + Real.pi) + |Real.log (s - d)|) volume 0 S :=
      (continuous_const.intervalIntegrable _ _).add
        (by simpa [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log' (a := 0 - d) (b := S - d)).abs.comp_sub_right d)
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_iff.mpr (by simp [measure_singleton] : volume {s : ℝ | ¬s ≠ d} = 0)] with s hsd hs
    rw [uIoc_of_le hS0] at hs
    have habs_pos : 0 < |s - d| := abs_pos.mpr (sub_ne_zero.mpr hsd)
    have habs_le : |s - d| ≤ Real.pi := abs_le.mpr ⟨by linarith [hs.1, hdπ], by linarith [hs.2, hSπ, hd]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have h1 : 1 + 5 * r * d / |s - d| = (|s - d| + 5 * r * d) / |s - d| := by field_simp [habs_pos.ne']
    rw [h1, Real.log_div (by positivity) habs_pos.ne', Real.log_abs]
    have h2 : Real.log (|s - d| + 5 * r * d) ≤ Real.log (5 * r * d + Real.pi) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [neg_abs_le (Real.log (s - d))]
  have hI_dp1 : IntervalIntegrable (fun s : ℝ => Real.log (1 + 5 * r * d / (s + d))) volume 0 S := by
    apply ContinuousOn.intervalIntegrable_of_Icc hS0
    intro s hs
    have hsp : 0 < s + d := by linarith [hs.1]
    have harg : 0 < 1 + 5 * r * d / (s + d) := by positivity
    exact ((continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      hsp.ne')).log harg.ne').continuousWithinAt
  have hI_dp2 : IntervalIntegrable (fun s : ℝ => Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))) volume 0 S := by
    have hm : Measurable (fun s : ℝ => Real.log (1 + 5 * r * d / (2 * Real.pi - d - s))) :=
      Real.measurable_log.comp (measurable_const.add (measurable_const.div (measurable_const.sub measurable_id)))
    have hdom : IntervalIntegrable (fun s : ℝ => Real.log (5 * r * d + 2 * Real.pi) + |Real.log (2 * Real.pi - d - s)|) volume 0 S :=
      (continuous_const.intervalIntegrable _ _).add
        (by simpa [sub_sub_cancel] using ((intervalIntegral.intervalIntegrable_log' (a := 2 * Real.pi - d - S) (b := 2 * Real.pi - d - 0)).abs.comp_sub_left (2 * Real.pi - d)).symm)
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_iff.mpr (by simp [measure_singleton] : volume {s : ℝ | ¬s ≠ 2 * Real.pi - d} = 0)] with s hsp hs
    rw [uIoc_of_le hS0] at hs
    have hpos : 0 < 2 * Real.pi - d - s := lt_of_le_of_ne (by linarith [hs.2, hSπ, hdπ]) (by intro heq; apply hsp; linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have h1 : 1 + 5 * r * d / (2 * Real.pi - d - s) = (2 * Real.pi - d - s + 5 * r * d) / (2 * Real.pi - d - s) := by
      field_simp [hpos.ne']
    rw [h1, Real.log_div (by positivity) hpos.ne']
    have h2 : Real.log (2 * Real.pi - d - s + 5 * r * d) ≤ Real.log (5 * r * d + 2 * Real.pi) :=
      Real.log_le_log (by positivity) (by linarith [hs.1, hd])
    linarith [neg_abs_le (Real.log (2 * Real.pi - d - s))]
  have hM_dW_int : IntervalIntegrable M_dW volume 0 S :=
    ((hI_poly.add (hI_dm.const_mul 2)).add (hI_dp1.const_mul 2)).add (hI_dp2.const_mul 2)
  have hM_dW_val : (∫ s in (0 : ℝ)..S, M_dW s) ≤ r * d * (86 + 88 * d) * (1 - Real.log r) := by
    dsimp only [M_dW]
    rw [intervalIntegral.integral_add ((hI_poly.add (hI_dm.const_mul 2)).add (hI_dp1.const_mul 2)) (hI_dp2.const_mul 2),
      intervalIntegral.integral_add (hI_poly.add (hI_dm.const_mul 2)) (hI_dp1.const_mul 2),
      intervalIntegral.integral_add hI_poly (hI_dm.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact near_deltaW_majorant_integral hd hdπ hr0 hr1 hS0 hS4 hSπ
  -- Measurability of W₀, W₁
  have hmW0 : Measurable (fun s => kernelW d (G₀ d) s (G₀ s)) := measurable_kernelW_phase d (G₀ d) hG₀
  have hmW1 : Measurable (fun s => kernelW d (G₁ d) s (G₁ s)) := measurable_kernelW_phase d (G₁ d) hG₁
  -- Part 1: Near ΔW multiplier ≤ 29 r (1 - log r)
  have hP1 : (1 / (4 * Real.pi * d * L)) *
      (∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
      29 * r * (1 - Real.log r) := by
    have hf_le : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) S →
        Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)| ≤ M_dW s := by
      filter_upwards [hae_miss] with s hmiss hs
      rw [uIoc_of_le hS0] at hs
      obtain ⟨hsd, hsπ⟩ := hmiss hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨hs.1, hs.2.trans hSπ⟩
      have hexp : Real.exp (-(G₁ s)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hsm])
      exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans
        (near_deltaW_pointwise hd hdπ hs.1 (hs.2.trans hS4) hsπ hsd hr0 hdt (hdiff s hsm))
    have hf_int : IntervalIntegrable
        (fun s => Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) volume 0 S := by
      have hm : Measurable (fun s => Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) :=
        (Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmW1.sub hmW0))
      refine hM_dW_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hf_le] with s hs hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact hs hmem
    have hint_le : (∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
        r * d * (86 + 88 * d) * (1 - Real.log r) := by
      have hmono : (∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
          ∫ s in (0 : ℝ)..S, M_dW s := by
        rw [intervalIntegral.integral_of_le hS0, intervalIntegral.integral_of_le hS0]
        refine integral_mono_ae hf_int.1 hM_dW_int.1 ?_
        show ∀ᵐ s ∂volume.restrict (Ioc 0 S), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hf_le] with s hs hmem; exact hs (by rwa [uIoc_of_le hS0])
      exact hmono.trans hM_dW_val
    have hcoeff : 1 / (4 * Real.pi * d * L) ≤ 1 / (4 * Real.pi * d) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right (by positivity) hL)
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)| :=
      intervalIntegral.integral_nonneg hS0 fun s _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hstep1 : (1 / (4 * Real.pi * d * L)) *
        (∫ s in (0 : ℝ)..S, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
        (1 / (4 * Real.pi * d)) * (r * d * (86 + 88 * d) * (1 - Real.log r)) :=
      mul_le_mul hcoeff hint_le hnn_int (by positivity)
    have heq : (1 / (4 * Real.pi * d)) * (r * d * (86 + 88 * d) * (1 - Real.log r)) =
        ((86 + 88 * d) / (4 * Real.pi)) * (r * (1 - Real.log r)) := by
      field_simp [hd.ne', Real.pi_pos.ne']; ring
    have hcap := near_deltaW_normalized_cap hdπ
    have hstep2 : ((86 + 88 * d) / (4 * Real.pi)) * (r * (1 - Real.log r)) ≤ 29 * (r * (1 - Real.log r)) :=
      mul_le_mul_of_nonneg_right hcap (mul_nonneg hr0.le (by linarith))
    linarith only [hstep1, heq, hstep2]
  -- Part 2: Near ΔK source ≤ (116 + 20) r (1 - log r)
  have hP2 : (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (0 : ℝ)..S, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      (116 + 20) * r * (1 - Real.log r) := by
    let M_comp : ℝ → ℝ := fun s => s * (6 * r * d + 24 * r * d / s)
    have hM_comp_int : IntervalIntegrable M_comp volume 0 S := by
      have hpoly : IntervalIntegrable (fun s : ℝ => 6 * r * d * s + 24 * r * d) volume 0 S :=
        ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _
      have hm : Measurable M_comp := measurable_id.mul (measurable_const.add (measurable_const.div measurable_id))
      refine hpoly.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hS0] at hs
      have heq : M_comp s = 6 * r * d * s + 24 * r * d := by dsimp only [M_comp]; field_simp [hs.1.ne']
      have hnn : 0 ≤ 6 * r * d * s + 24 * r * d := add_nonneg (mul_nonneg (by positivity) hs.1.le) (by positivity)
      dsimp only
      rw [heq, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hM_dW_s_int : IntervalIntegrable (fun s => 4 * d * M_dW s) volume 0 S :=
      hM_dW_int.const_mul (4 * d)
    have hf_le : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) S →
        s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|) ≤
        4 * d * M_dW s + M_comp s := by
      filter_upwards [hae_miss] with s hmiss hs
      rw [uIoc_of_le hS0] at hs
      obtain ⟨hsd, hsπ⟩ := hmiss hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨hs.1, hs.2.trans hSπ⟩
      have hexp : Real.exp (-(G₁ s)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hsm])
      have hK_tri : |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)| ≤
          |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)| +
          |2 * correctionH (G₁ d) * kernelU s (G₁ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s)| := by
        unfold kernelCorrected
        have heq : (kernelW d (G₁ d) s (G₁ s) - 2 * correctionH (G₁ d) * kernelU s (G₁ s)) -
            (kernelW d (G₀ d) s (G₀ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s)) =
            (kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)) -
            (2 * correctionH (G₁ d) * kernelU s (G₁ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s)) := by ring
        rw [heq]; exact abs_sub _ _
      have hdW := near_deltaW_pointwise hd hdπ hs.1 (hs.2.trans hS4) hsπ hsd hr0 hdt (hdiff s hsm)
      have hcomp_raw := near_compensation_pointwise hd hs.1 hsπ.le ht0_nn ht1_nn ht0_cone hdt (hdiff s hsm)
      have hcomp : |2 * correctionH (G₁ d) * kernelU s (G₁ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s)| ≤
          6 * r * d + 24 * r * d / s := by
        have hU1_nn : 0 ≤ kernelU s (G₁ s) := by
          unfold kernelU
          have hN : 0 < kernelN s (G₁ s) := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs.1) (by norm_num))
            (kernelN_ge_sq_div_five (by rw [abs_of_pos hs.1]; exact hsπ.le))
          exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr (h1_nn s hsm)) hN.le)
        have hh0_nn : 0 ≤ correctionH (G₀ d) := by
          unfold correctionH
          have : Real.exp (-(G₀ d)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
          linarith
        have hsplit : 2 * correctionH (G₁ d) * kernelU s (G₁ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s) =
            2 * (correctionH (G₁ d) - correctionH (G₀ d)) * kernelU s (G₁ s) +
            2 * correctionH (G₀ d) * (kernelU s (G₁ s) - kernelU s (G₀ s)) := by ring
        rw [hsplit]
        have htri := abs_add_le (2 * (correctionH (G₁ d) - correctionH (G₀ d)) * kernelU s (G₁ s))
          (2 * correctionH (G₀ d) * (kernelU s (G₁ s) - kernelU s (G₀ s)))
        have ha1 : |2 * (correctionH (G₁ d) - correctionH (G₀ d)) * kernelU s (G₁ s)| =
            2 * |correctionH (G₁ d) - correctionH (G₀ d)| * kernelU s (G₁ s) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hU1_nn]
        have ha2 : |2 * correctionH (G₀ d) * (kernelU s (G₁ s) - kernelU s (G₀ s))| =
            2 * correctionH (G₀ d) * |kernelU s (G₁ s) - kernelU s (G₀ s)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hh0_nn]
        rw [ha1, ha2] at htri
        exact htri.trans hcomp_raw
      have hs4d : s ≤ 4 * d := hs.2.trans hS4
      have hM_nn : 0 ≤ M_dW s := le_trans (abs_nonneg _) hdW
      have h1 : s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|) ≤
          s * (M_dW s + (6 * r * d + 24 * r * d / s)) := by
        apply mul_le_mul_of_nonneg_left _ hs.1.le
        exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (hK_tri.trans (add_le_add hdW hcomp))
      have h2 : s * M_dW s ≤ 4 * d * M_dW s := mul_le_mul_of_nonneg_right hs4d hM_nn
      rw [mul_add] at h1
      dsimp only [M_comp]
      exact h1.trans (add_le_add_right h2 _)
    have hmK0 : Measurable (fun s => kernelCorrected d (G₀ d) s (G₀ s)) := measurable_corrected_phase d (G₀ d) hG₀
    have hmK1 : Measurable (fun s => kernelCorrected d (G₁ d) s (G₁ s)) := measurable_corrected_phase d (G₁ d) hG₁
    have hf_int : IntervalIntegrable
        (fun s => s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|))
        volume 0 S := by
      have hm : Measurable (fun s => s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) :=
        measurable_id.mul ((Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmK1.sub hmK0)))
      refine (hM_dW_s_int.add hM_comp_int).mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hf_le] with s hs hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by rw [uIoc_of_le hS0] at hmem; exact hmem.1.le)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))]
      exact hs hmem
    have hint_le : (∫ s in (0 : ℝ)..S, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        4 * d * (∫ s in (0 : ℝ)..S, M_dW s) + ∫ s in (0 : ℝ)..S, M_comp s := by
      have h1 : (∫ s in (0 : ℝ)..S, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
          ∫ s in (0 : ℝ)..S, (4 * d * M_dW s + M_comp s) := by
        rw [intervalIntegral.integral_of_le hS0, intervalIntegral.integral_of_le hS0]
        refine integral_mono_ae hf_int.1 (hM_dW_s_int.add hM_comp_int).1 ?_
        show ∀ᵐ s ∂volume.restrict (Ioc 0 S), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hf_le] with s hs hmem; exact hs (by rwa [uIoc_of_le hS0])
      rw [intervalIntegral.integral_add hM_dW_s_int hM_comp_int, intervalIntegral.integral_const_mul] at h1
      exact h1
    have hcoeff : 1 / (4 * Real.pi * d ^ 2 * L) ≤ 1 / (4 * Real.pi * d ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right (by positivity) hL)
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..S, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|) :=
      intervalIntegral.integral_nonneg hS0 fun s hs => mul_nonneg hs.1 (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    have hpartA : (1 / (4 * Real.pi * d ^ 2)) * (4 * d * (∫ s in (0 : ℝ)..S, M_dW s)) ≤
        116 * r * (1 - Real.log r) := by
      have h1 : (1 / (4 * Real.pi * d ^ 2)) * (4 * d * (∫ s in (0 : ℝ)..S, M_dW s)) ≤
          (1 / (4 * Real.pi * d ^ 2)) * (4 * d * (r * d * (86 + 88 * d) * (1 - Real.log r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_dW_val (by positivity)) (by positivity)
      have heq : (1 / (4 * Real.pi * d ^ 2)) * (4 * d * (r * d * (86 + 88 * d) * (1 - Real.log r))) =
          4 * ((86 + 88 * d) / (4 * Real.pi)) * (r * (1 - Real.log r)) := by
        field_simp [hd.ne', Real.pi_pos.ne']; ring
      have hcap := near_deltaW_normalized_cap hdπ
      have h2 : 4 * ((86 + 88 * d) / (4 * Real.pi)) * (r * (1 - Real.log r)) ≤ 116 * r * (1 - Real.log r) := by
        have := mul_le_mul_of_nonneg_right hcap (mul_nonneg hr0.le (by linarith : 0 ≤ 1 - Real.log r))
        linarith
      linarith only [h1, heq, h2]
    have hpartB : (1 / (4 * Real.pi * d ^ 2)) * (∫ s in (0 : ℝ)..S, M_comp s) ≤ 20 * r * (1 - Real.log r) := by
      have h1 := near_compensation_integral_cap hd hdπ hr0.le hS0 hS4
      have h2 : 20 * r ≤ 20 * r * (1 - Real.log r) := le_mul_of_one_le_right (by positivity) hlog_ge1
      exact h1.trans h2
    have hcomb := mul_le_mul hcoeff hint_le hnn_int (by positivity)
    rw [mul_add] at hcomb
    linarith only [hcomb, hpartA, hpartB]
  -- Shared rescaled density majorant on 0..S
  let Ustar := 2 * Real.pi / d - 1
  let M_W0 : ℝ → ℝ := fun u => 26 + 4 * |Real.log u| + 2 * logNegPos (u - 1) + 2 * logNegPos (Ustar - u)
  obtain ⟨hMom1, hMom2⟩ := near_density_majorant_moments hd hdπ hS0 hS4 hSπ
  have hI_MW0_u : IntervalIntegrable (fun u => u * M_W0 u) volume 0 (S / d) := by
    have hA0 : 0 ≤ S / d := div_nonneg hS0 hd.le
    have hA4 : S / d ≤ 4 := (div_le_iff₀ hd).mpr hS4
    have hI_ulog : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume 0 (S / d) :=
      ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 4)).abs.continuousOn_mul
        continuous_id.continuousOn).mono_set (uIcc_subset_uIcc (by simp) (by simp [hA0, hA4]))
    have hI_l1 : IntervalIntegrable (fun u => logNegPos (u - 1)) volume 0 (S / d) := by
      simpa [sub_add_cancel] using (logNegPos_intervalIntegrable (0 - 1) (S / d - 1)).comp_sub_right 1
    have hI_l2 : IntervalIntegrable (fun u => logNegPos (Ustar - u)) volume 0 (S / d) := by
      simpa [sub_sub_cancel] using ((logNegPos_intervalIntegrable (Ustar - S / d) (Ustar - 0)).comp_sub_left Ustar).symm
    have heq : (fun u => u * M_W0 u) = fun u => ((26 * u + 4 * (u * |Real.log u|)) +
        2 * u * logNegPos (u - 1)) + 2 * u * logNegPos (Ustar - u) := by
      ext u; dsimp only [M_W0]; ring
    rw [heq]
    exact ((((continuous_const.mul continuous_id).intervalIntegrable _ _).add (hI_ulog.const_mul 4)).add
      (hI_l1.continuousOn_mul (continuous_const.mul continuous_id).continuousOn)).add
      (hI_l2.continuousOn_mul (continuous_const.mul continuous_id).continuousOn)
  have hI_MW0_u2 : IntervalIntegrable (fun u => u ^ 2 * M_W0 u) volume 0 (S / d) := by
    have hA0 : 0 ≤ S / d := div_nonneg hS0 hd.le
    have hA4 : S / d ≤ 4 := (div_le_iff₀ hd).mpr hS4
    have hI_u2log : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume 0 (S / d) :=
      ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 4)).abs.continuousOn_mul
        (continuous_pow 2).continuousOn).mono_set (uIcc_subset_uIcc (by simp) (by simp [hA0, hA4]))
    have hI_l1 : IntervalIntegrable (fun u => logNegPos (u - 1)) volume 0 (S / d) := by
      simpa [sub_add_cancel] using (logNegPos_intervalIntegrable (0 - 1) (S / d - 1)).comp_sub_right 1
    have hI_l2 : IntervalIntegrable (fun u => logNegPos (Ustar - u)) volume 0 (S / d) := by
      simpa [sub_sub_cancel] using ((logNegPos_intervalIntegrable (Ustar - S / d) (Ustar - 0)).comp_sub_left Ustar).symm
    have heq : (fun u => u ^ 2 * M_W0 u) = fun u => ((26 * u ^ 2 + 4 * (u ^ 2 * |Real.log u|)) +
        2 * u ^ 2 * logNegPos (u - 1)) + 2 * u ^ 2 * logNegPos (Ustar - u) := by
      ext u; dsimp only [M_W0]; ring
    rw [heq]
    exact ((((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _).add (hI_u2log.const_mul 4)).add
      (hI_l1.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn)).add
      (hI_l2.continuousOn_mul (continuous_const.mul (continuous_pow 2)).continuousOn)
  -- Part 3: Near density multiplier ≤ 65 r
  have hP3 : (1 / (4 * Real.pi * d * L)) *
      (∫ s in (0 : ℝ)..S, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
      65 * r := by
    have hdom_int : IntervalIntegrable (fun s => r * d * ((s / d) * M_W0 (s / d))) volume 0 S := by
      have h1 : IntervalIntegrable (fun s => (s / d) * M_W0 (s / d)) volume 0 S := by
        simpa [div_eq_mul_inv, inv_mul_cancel_right₀ hd.ne'] using hI_MW0_u.comp_mul_right d⁻¹
      exact h1.const_mul (r * d)
    have hf_le : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) S →
        |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)| ≤
        r * d * ((s / d) * M_W0 (s / d)) := by
      filter_upwards [hae_miss] with s hmiss hs
      rw [uIoc_of_le hS0] at hs
      obtain ⟨hsd, hsπ⟩ := hmiss hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨hs.1, hs.2.trans hSπ⟩
      have hexp : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ r * s :=
        (abs_exp_neg_sub_le (h1_nn s hsm) (h0_nn s hsm)).trans (hdiff s hsm)
      have hW0 := near_W0_pointwise_wide hd hdπ hs.1 (hs.2.trans hS4) hsπ hsd
        ht0_nn ht0_cone ht0_cap (h0_nn s hsm) (h0_cone s hsm) (h0_cap s hsm)
      have hmul := mul_le_mul hexp hW0 (abs_nonneg _) (mul_nonneg hr0.le hs.1.le)
      have heq : r * s * M_W0 (s / d) = r * d * ((s / d) * M_W0 (s / d)) := by
        field_simp [hd.ne']; ring
      exact hmul.trans_eq heq
    have hf_int : IntervalIntegrable
        (fun s => |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) volume 0 S := by
      have hm : Measurable (fun s => |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) :=
        (continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
          (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmW0)
      refine hdom_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hf_le] with s hs hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hs hmem
    have hint_le : (∫ s in (0 : ℝ)..S, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
        r * d ^ 2 * 260 := by
      have h1 : (∫ s in (0 : ℝ)..S, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
          ∫ s in (0 : ℝ)..S, r * d * ((s / d) * M_W0 (s / d)) := by
        rw [intervalIntegral.integral_of_le hS0, intervalIntegral.integral_of_le hS0]
        refine integral_mono_ae hf_int.1 hdom_int.1 ?_
        show ∀ᵐ s ∂volume.restrict (Ioc 0 S), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hf_le] with s hs hmem; exact hs (by rwa [uIoc_of_le hS0])
      rw [intervalIntegral.integral_const_mul] at h1
      have hsub := intervalIntegral.integral_comp_div (fun u => u * M_W0 u) hd.ne' (a := (0 : ℝ)) (b := S)
      simp only [zero_div] at hsub
      rw [hsub] at h1
      have h2 : r * d * (d * ∫ u in (0 : ℝ)..(S / d), u * M_W0 u) ≤ r * d * (d * 260) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMom1 hd.le) (by positivity)
      have heq : r * d * (d * 260) = r * d ^ 2 * 260 := by ring
      exact h1.trans (h2.trans_eq heq)
    have hcoeff : 1 / (4 * Real.pi * d * L) ≤ 1 / (4 * Real.pi * d) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right (by positivity) hL)
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..S, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)| :=
      intervalIntegral.integral_nonneg hS0 fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h1 := mul_le_mul hcoeff hint_le hnn_int (by positivity)
    have h2 : (1 / (4 * Real.pi * d)) * (r * d ^ 2 * 260) = (d / Real.pi) * (65 * r) := by
      field_simp [hd.ne', Real.pi_pos.ne']; ring
    have hdp : d / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hdπ
    have h3 : (d / Real.pi) * (65 * r) ≤ 1 * (65 * r) := mul_le_mul_of_nonneg_right hdp (by positivity)
    linarith only [h1, h2, h3]
  -- Part 4: Near density source ≤ 295 r
  have hP4 : (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (0 : ℝ)..S, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      295 * r := by
    let M_C0 : ℝ → ℝ := fun u => 2 * correctionH (G₀ d) * (3 + 2 / (d * u))
    have hMomC := near_compensation_baseline_moment hd hS0 hS4 ht0_nn ht0_cone
    have hh0 : 0 ≤ correctionH (G₀ d) := by
      unfold correctionH
      have : Real.exp (-(G₀ d)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hI_MC0 : IntervalIntegrable (fun u => u ^ 2 * M_C0 u) volume 0 (S / d) := by
      have hA0 : 0 ≤ S / d := div_nonneg hS0 hd.le
      have hpoly : IntervalIntegrable (fun u : ℝ => 6 * correctionH (G₀ d) * u ^ 2 +
          4 * correctionH (G₀ d) / d * u) volume 0 (S / d) :=
        ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hm : Measurable (fun u => u ^ 2 * M_C0 u) :=
        (measurable_id.pow_const 2).mul (measurable_const.mul (measurable_const.add (measurable_const.div (measurable_const.mul measurable_id))))
      refine hpoly.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ u ∂volume.restrict (uIoc 0 (S / d)), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le hA0] at hu
      have heq : u ^ 2 * M_C0 u = 6 * correctionH (G₀ d) * u ^ 2 + 4 * correctionH (G₀ d) / d * u := by
        dsimp only [M_C0]; field_simp [hd.ne', hu.1.ne']; ring
      have hnn : 0 ≤ 6 * correctionH (G₀ d) * u ^ 2 + 4 * correctionH (G₀ d) / d * u :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) hu.1.le)
      dsimp only
      rw [heq, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hdom_int : IntervalIntegrable
        (fun s => r * d ^ 2 * ((s / d) ^ 2 * M_W0 (s / d) + (s / d) ^ 2 * M_C0 (s / d))) volume 0 S := by
      have h1 : IntervalIntegrable (fun s => (s / d) ^ 2 * M_W0 (s / d) + (s / d) ^ 2 * M_C0 (s / d)) volume 0 S := by
        simpa [div_eq_mul_inv, inv_mul_cancel_right₀ hd.ne'] using (hI_MW0_u2.add hI_MC0).comp_mul_right d⁻¹
      exact h1.const_mul (r * d ^ 2)
    have hf_le : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) S →
        s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|) ≤
        r * d ^ 2 * ((s / d) ^ 2 * M_W0 (s / d) + (s / d) ^ 2 * M_C0 (s / d)) := by
      filter_upwards [hae_miss] with s hmiss hs
      rw [uIoc_of_le hS0] at hs
      obtain ⟨hsd, hsπ⟩ := hmiss hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨hs.1, hs.2.trans hSπ⟩
      have hexp : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ r * s :=
        (abs_exp_neg_sub_le (h1_nn s hsm) (h0_nn s hsm)).trans (hdiff s hsm)
      have hW0 := near_W0_pointwise_wide hd hdπ hs.1 (hs.2.trans hS4) hsπ hsd
        ht0_nn ht0_cone ht0_cap (h0_nn s hsm) (h0_cone s hsm) (h0_cap s hsm)
      have hU0 : kernelU s (G₀ s) ≤ 3 + 2 / s :=
        kernelU_le_three_add_two_div hs.1 hsπ.le
      have hU_nn : 0 ≤ kernelU s (G₀ s) := by
        unfold kernelU
        have hN : 0 < kernelN s (G₀ s) := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs.1) (by norm_num))
          (kernelN_ge_sq_div_five (by rw [abs_of_pos hs.1]; exact hsπ.le))
        exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr (h0_nn s hsm)) hN.le)
      have hK0 : |kernelCorrected d (G₀ d) s (G₀ s)| ≤ M_W0 (s / d) + M_C0 (s / d) := by
        unfold kernelCorrected
        have h1 : |kernelW d (G₀ d) s (G₀ s) - 2 * correctionH (G₀ d) * kernelU s (G₀ s)| ≤
            |kernelW d (G₀ d) s (G₀ s)| + |2 * correctionH (G₀ d) * kernelU s (G₀ s)| := abs_sub _ _
        have h2 : |2 * correctionH (G₀ d) * kernelU s (G₀ s)| = 2 * correctionH (G₀ d) * kernelU s (G₀ s) :=
          abs_of_nonneg (mul_nonneg (by linarith) hU_nn)
        have h3 : 2 * correctionH (G₀ d) * kernelU s (G₀ s) ≤ M_C0 (s / d) := by
          dsimp only [M_C0]
          rw [mul_div_cancel₀ s hd.ne']
          exact mul_le_mul_of_nonneg_left hU0 (by linarith)
        linarith
      have hmul : s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|) ≤
          s * (r * s * (M_W0 (s / d) + M_C0 (s / d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hexp hK0 (abs_nonneg _) (mul_nonneg hr0.le hs.1.le)) hs.1.le
      have heq : s * (r * s * (M_W0 (s / d) + M_C0 (s / d))) =
          r * d ^ 2 * ((s / d) ^ 2 * M_W0 (s / d) + (s / d) ^ 2 * M_C0 (s / d)) := by
        field_simp [hd.ne']; ring
      exact hmul.trans_eq heq
    have hmK0 : Measurable (fun s => kernelCorrected d (G₀ d) s (G₀ s)) := measurable_corrected_phase d (G₀ d) hG₀
    have hf_int : IntervalIntegrable
        (fun s => s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) volume 0 S := by
      have hm : Measurable (fun s => s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) :=
        measurable_id.mul ((continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
          (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmK0))
      refine hdom_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc 0 S), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hf_le] with s hs hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by rw [uIoc_of_le hS0] at hmem; exact hmem.1.le)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
      exact hs hmem
    have hint_le : (∫ s in (0 : ℝ)..S, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        r * d ^ 3 * 1180 := by
      have h1 : (∫ s in (0 : ℝ)..S, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
          ∫ s in (0 : ℝ)..S, r * d ^ 2 * ((s / d) ^ 2 * M_W0 (s / d) + (s / d) ^ 2 * M_C0 (s / d)) := by
        rw [intervalIntegral.integral_of_le hS0, intervalIntegral.integral_of_le hS0]
        refine integral_mono_ae hf_int.1 hdom_int.1 ?_
        show ∀ᵐ s ∂volume.restrict (Ioc 0 S), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hf_le] with s hs hmem; exact hs (by rwa [uIoc_of_le hS0])
      rw [intervalIntegral.integral_const_mul] at h1
      have hsub := intervalIntegral.integral_comp_div
        (fun u => u ^ 2 * M_W0 u + u ^ 2 * M_C0 u) hd.ne' (a := (0 : ℝ)) (b := S)
      simp only [zero_div] at hsub
      rw [hsub, intervalIntegral.integral_add hI_MW0_u2 hI_MC0] at h1
      have hsum : (∫ u in (0 : ℝ)..(S / d), u ^ 2 * M_W0 u) + (∫ u in (0 : ℝ)..(S / d), u ^ 2 * M_C0 u) ≤ 1180 := by
        linarith only [hMom2, hMomC]
      have h2 : r * d ^ 2 * (d * ((∫ u in (0 : ℝ)..(S / d), u ^ 2 * M_W0 u) +
          ∫ u in (0 : ℝ)..(S / d), u ^ 2 * M_C0 u)) ≤ r * d ^ 2 * (d * 1180) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hd.le) (by positivity)
      have heq : r * d ^ 2 * (d * 1180) = r * d ^ 3 * 1180 := by ring
      exact h1.trans (h2.trans_eq heq)
    have hcoeff : 1 / (4 * Real.pi * d ^ 2 * L) ≤ 1 / (4 * Real.pi * d ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right (by positivity) hL)
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..S, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|) :=
      intervalIntegral.integral_nonneg hS0 fun _ hs => mul_nonneg hs.1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h1 := mul_le_mul hcoeff hint_le hnn_int (by positivity)
    have h2 : (1 / (4 * Real.pi * d ^ 2)) * (r * d ^ 3 * 1180) = (d / Real.pi) * (295 * r) := by
      field_simp [hd.ne', Real.pi_pos.ne']; ring
    have hdp : d / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hdπ
    have h3 : (d / Real.pi) * (295 * r) ≤ 1 * (295 * r) := mul_le_mul_of_nonneg_right hdp (by positivity)
    linarith only [h1, h2, h3]
  exact ⟨hP1, hP2, hP3, hP4⟩

#print axioms kernelN_ge_sq_div_five
#print axioms kernelN_le_quadratic_wide
#print axioms near_W0_pointwise_wide
#print axioms near_density_majorant_moments
#print axioms near_compensation_baseline_moment
#print axioms near_boundary_integrals_wide
end VortexM2
