import VortexM2.PeriodicLogDecomp
import VortexM2.LogShiftIntegral

open Set MeasureTheory
namespace VortexM2

/-- Exact logarithmic shift bound for `a = 5r`, `0 < r ≤ 1/100`, `0 < A ≤ 4`:
`∫_0^A log(1 + 5r / v) dv ≤ 5 r (1 - log r)`. -/
theorem log_one_add_five_r_integral_le {r A : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hA0 : 0 < A) (hA4 : A ≤ 4) :
    (∫ v in (0 : ℝ)..A, Real.log (1 + 5 * r / v)) ≤ 5 * r * (1 - Real.log r) := by
  have h5r : 0 < 5 * r := by positivity
  have h1 := log_one_add_shift_bound h5r hA0
  have hratio : 1 + A / (5 * r) ≤ 1 / r := by
    have hA_div : A / (5 * r) ≤ 4 / (5 * r) := div_le_div_of_nonneg_right hA4 h5r.le
    have h1_le : (1 : ℝ) ≤ 1 / (5 * r) := by
      rw [le_div_iff₀ h5r]; linarith
    have heq : 1 / (5 * r) + 4 / (5 * r) = 1 / r := by
      field_simp [hr0.ne']; ring
    linarith
  have hlog : Real.log (1 + A / (5 * r)) ≤ -Real.log r := by
    have hp : 0 < 1 + A / (5 * r) := by positivity
    calc
      Real.log (1 + A / (5 * r)) ≤ Real.log (1 / r) := Real.log_le_log hp hratio
      _ = -Real.log r := by rw [one_div, Real.log_inv]
  have h2 : 5 * r * (1 + Real.log (1 + A / (5 * r))) ≤ 5 * r * (1 - Real.log r) := by
    apply mul_le_mul_of_nonneg_left _ h5r.le
    linarith
  exact h1.trans h2

/-- Lemma `lem:elem-kernel`(iii) second part: `|U_y(s, y)| ≤ 5 / s²` for `0 < s ≤ π`. -/
theorem kernelUy_abs_le_five_div_sq {s y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) :
    |(1 - Real.cosh y * Real.cos s) / (kernelN s y) ^ 2| ≤ 5 / s ^ 2 := by
  have hN : (2 / Real.pi ^ 2) * s ^ 2 ≤ kernelN s y :=
    kernelN_angular_minorant (by rwa [abs_of_pos hs])
  have hNpos : 0 < kernelN s y := lt_of_lt_of_le (by positivity) hN
  -- Identity: (cosh y - cos s)^2 - (1 - cosh y cos s)^2 = sinh^2 y sin^2 s ≥ 0
  have hid : (kernelN s y) ^ 2 - (1 - Real.cosh y * Real.cos s) ^ 2 =
      (Real.sinh y * Real.sin s) ^ 2 := by
    unfold kernelN
    have hch := Real.cosh_sq y
    have hcs := Real.sin_sq_add_cos_sq s
    nlinarith
  have hnum : |1 - Real.cosh y * Real.cos s| ≤ kernelN s y := by
    have hsq : (1 - Real.cosh y * Real.cos s) ^ 2 ≤ (kernelN s y) ^ 2 := by
      nlinarith [sq_nonneg (Real.sinh y * Real.sin s)]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hNpos.le]
    exact Real.sqrt_le_sqrt hsq
  have hstep1 : |(1 - Real.cosh y * Real.cos s) / (kernelN s y) ^ 2| ≤ 1 / kernelN s y := by
    rw [abs_div, abs_pow, abs_of_pos hNpos]
    have := div_le_div_of_nonneg_right hnum (sq_nonneg (kernelN s y))
    have heq : kernelN s y / (kernelN s y) ^ 2 = 1 / kernelN s y := by
      field_simp [hNpos.ne']; ring
    linarith
  have hstep2 : 1 / kernelN s y ≤ Real.pi ^ 2 / (2 * s ^ 2) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have : 1 * (2 * s ^ 2) ≤ Real.pi ^ 2 * kernelN s y := by
      have hm := mul_le_mul_of_nonneg_left hN (sq_nonneg Real.pi)
      have heq : Real.pi ^ 2 * (2 / Real.pi ^ 2 * s ^ 2) = 2 * s ^ 2 := by
        field_simp [Real.pi_pos.ne']
      linarith
    exact this
  have hstep3 : Real.pi ^ 2 / (2 * s ^ 2) ≤ 5 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg s]
  exact hstep1.trans (hstep2.trans hstep3)

/-- Vertical Lipschitz bound on `U(s, ·)`: `|U(s, y₁) - U(s, y₀)| ≤ (5 / s²) * |y₁ - y₀|`. -/
theorem kernelU_vertical_lipschitz {s y₀ y₁ : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) :
    |kernelU s y₁ - kernelU s y₀| ≤ (5 / s ^ 2) * |y₁ - y₀| := by
  have hNpos (y : ℝ) : 0 < kernelN s y :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2 * s ^ 2)
      (kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs]))
  have hD (y : ℝ) : HasDerivAt (kernelU s) ((1 - Real.cosh y * Real.cos s) / (kernelN s y) ^ 2) y := by
    have h1 := Real.hasDerivAt_sinh y
    have h2 : HasDerivAt (kernelN s) (Real.sinh y) y := (Real.hasDerivAt_cosh y).sub_const (Real.cos s)
    have h3 := (h1.div h2 (hNpos y).ne').const_add (1 : ℝ)
    convert h3 using 1
    have hne : Real.cosh y - Real.cos s ≠ 0 := (hNpos y).ne'
    unfold kernelN
    have hch := Real.cosh_sq y
    field_simp [hne]
    nlinarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := kernelU s) (f' := fun y => (1 - Real.cosh y * Real.cos s) / (kernelN s y) ^ 2)
      (C := 5 / s ^ 2) (s := univ)
      (fun y _ => (hD y).hasDerivWithinAt)
      (fun y _ => by simpa only [Real.norm_eq_abs] using kernelUy_abs_le_five_div_sq hs hsπ)
      convex_univ (mem_univ y₀) (mem_univ y₁)

/-- Near-source compensation term bound (Step 1 of `thm:moduli`, wide-cone `κ₊ = 2, c_Q = 2`):
`2 |h(t₁) - h(t₀)| U(s, y₁) + 2 h(t₀) |U(s, y₁) - U(s, y₀)| ≤ 6 r d + 24 r d / s`. -/
theorem near_compensation_pointwise {d s t₀ t₁ y₀ y₁ r : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (ht0_nn : 0 ≤ t₀) (ht1_nn : 0 ≤ t₁) (ht0_cone : t₀ ≤ 2 * d)
    (hdt : |t₁ - t₀| ≤ r * d) (hdy : |y₁ - y₀| ≤ r * s) :
    2 * |correctionH t₁ - correctionH t₀| * kernelU s y₁ +
      2 * correctionH t₀ * |kernelU s y₁ - kernelU s y₀| ≤
      6 * r * d + 24 * r * d / s := by
  have hH_lip : |correctionH t₁ - correctionH t₀| ≤ r * d := by
    have h1 : |correctionH t₁ - correctionH t₀| ≤ |t₁ - t₀| := by
      simpa only [Real.norm_eq_abs, one_mul] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := correctionH) (f' := fun t => Real.exp (-t)) (C := 1) (s := Ici 0)
          (fun t _ => (correctionH_deriv t).hasDerivWithinAt)
          (fun t ht => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ t from ht]))
          (convex_Ici 0) ht0_nn ht1_nn
    exact h1.trans hdt
  have hH_nn : 0 ≤ correctionH t₀ := by
    unfold correctionH
    have : Real.exp (-t₀) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hH_le : correctionH t₀ ≤ 2 * d := by
    unfold correctionH
    have : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    linarith
  have hU_le : kernelU s y₁ ≤ 3 + 2 / s := kernelU_le_three_add_two_div hs hsπ
  have hU_lip : |kernelU s y₁ - kernelU s y₀| ≤ 5 * r / s := by
    have h1 := kernelU_vertical_lipschitz (y₀ := y₀) (y₁ := y₁) hs hsπ
    have h2 := mul_le_mul_of_nonneg_left hdy (show (0 : ℝ) ≤ 5 / s ^ 2 by positivity)
    have heq : (5 / s ^ 2) * (r * s) = 5 * r / s := by field_simp [hs.ne']; ring
    linarith
  have hA : 2 * |correctionH t₁ - correctionH t₀| * kernelU s y₁ ≤ 2 * (r * d) * (3 + 2 / s) := by
    have h1 : 0 ≤ 2 * |correctionH t₁ - correctionH t₀| := by positivity
    have h2 : 0 ≤ 3 + 2 / s := by positivity
    calc
      2 * |correctionH t₁ - correctionH t₀| * kernelU s y₁
          ≤ 2 * |correctionH t₁ - correctionH t₀| * (3 + 2 / s) := mul_le_mul_of_nonneg_left hU_le h1
      _ ≤ 2 * (r * d) * (3 + 2 / s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_lip (by norm_num)) h2
  have hB : 2 * correctionH t₀ * |kernelU s y₁ - kernelU s y₀| ≤ 2 * (2 * d) * (5 * r / s) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) hU_lip
      (abs_nonneg _) (by positivity)
  have heq : 2 * (r * d) * (3 + 2 / s) + 2 * (2 * d) * (5 * r / s) = 6 * r * d + 24 * r * d / s := by
    field_simp [hs.ne']; ring
  linarith

/-- Helper for Lemma `lem:A-lipschitz`: `U(s, y) ≤ 1 + π / (2 s)` on `(0, π/2]`,
and `U(s, y) ≤ 2` on `[π/2, π]`. -/
theorem kernelU_angular_lipschitz_upper {s y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) (hy : 0 ≤ y) :
    (s ≤ Real.pi / 2 → kernelU s y ≤ 1 + Real.pi / (2 * s)) ∧
    (Real.pi / 2 ≤ s → kernelU s y ≤ 2) := by
  have hN : 0 < kernelN s y :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2 * s ^ 2)
      (kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs]))
  have hsh0 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy
  constructor
  · intro hle
    have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
    have hsin_ge : 2 * s / Real.pi ≤ Real.sin s := by
      have h := Real.mul_le_sin hs.le hle
      have heq : 2 * s / Real.pi = 2 / Real.pi * s := by ring
      linarith
    have hprod : Real.sinh y * Real.sin s ≤ kernelN s y := by
      have hid : (kernelN s y) ^ 2 - (Real.sinh y * Real.sin s) ^ 2 =
          (1 - Real.cosh y * Real.cos s) ^ 2 := by
        unfold kernelN
        have hch := Real.cosh_sq y
        have hcs := Real.sin_sq_add_cos_sq s
        nlinarith
      have hsq : (Real.sinh y * Real.sin s) ^ 2 ≤ (kernelN s y) ^ 2 := by
        nlinarith [sq_nonneg (1 - Real.cosh y * Real.cos s)]
      rw [← Real.sqrt_sq (mul_nonneg hsh0 hsin_pos.le), ← Real.sqrt_sq hN.le]
      exact Real.sqrt_le_sqrt hsq
    have hdiv1 : Real.sinh y / kernelN s y ≤ 1 / Real.sin s := by
      rw [div_le_div_iff₀ hN hsin_pos]
      linarith
    have hdiv2 : 1 / Real.sin s ≤ Real.pi / (2 * s) := by
      rw [div_le_div_iff₀ hsin_pos (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le
      have heq : Real.pi * (2 * s / Real.pi) = 2 * s := by field_simp [Real.pi_pos.ne']
      linarith
    unfold kernelU
    linarith
  · intro hge
    have hcos_le : Real.cos s ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    have hsh_lt : Real.sinh y ≤ Real.cosh y := by
      have : Real.cosh y - Real.sinh y = Real.exp (-y) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      linarith [Real.exp_pos (-y)]
    have hsh_le_N : Real.sinh y ≤ kernelN s y := by
      unfold kernelN; linarith
    have hdiv : Real.sinh y / kernelN s y ≤ 1 := (div_le_one hN).mpr hsh_le_N
    unfold kernelU
    linarith

/-- Exact integral constant `9π/16` in Lemma `lem:A-lipschitz`. -/
theorem angular_lipschitz_integral_identity :
    (1 / (2 * Real.pi)) *
      ((∫ s in (0 : ℝ)..(Real.pi / 2), (s + Real.pi / 2)) +
       (∫ s in (Real.pi / 2)..Real.pi, (2 * s))) = 9 * Real.pi / 16 := by
  have h1 : (∫ s in (0 : ℝ)..(Real.pi / 2), (s + Real.pi / 2)) = 3 * Real.pi ^ 2 / 8 := by
    rw [intervalIntegral.integral_add (f := fun s : ℝ => s) (g := fun _ : ℝ => Real.pi / 2)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    rw [integral_id, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have h2 : (∫ s in (Real.pi / 2)..Real.pi, (2 * s)) = 3 * Real.pi ^ 2 / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [h1, h2]
  field_simp [Real.pi_pos.ne']
  ring

#print axioms log_one_add_five_r_integral_le
#print axioms kernelUy_abs_le_five_div_sq
#print axioms kernelU_vertical_lipschitz
#print axioms near_compensation_pointwise
#print axioms kernelU_angular_lipschitz_upper
#print axioms angular_lipschitz_integral_identity
end VortexM2
