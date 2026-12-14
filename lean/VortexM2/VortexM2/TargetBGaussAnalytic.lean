import VortexM2.TargetBIntegrableAndTails
import VortexM2.Gauss32AnalyticError
import VortexM2.ConcreteTraceLogCaps
import Mathlib.Analysis.Analytic.IsolatedZeros

open Set Finset MeasureTheory Metric Filter
open scoped Topology
namespace VortexM2

/-! ### Part 1: Complex Bernstein Ellipse Bound (`R = 5/4`) -/

private theorem complex_exists_sq_eq (c : ℂ) : ∃ s : ℂ, s ^ 2 = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · refine ⟨Complex.exp ((1 / 2 : ℂ) * Complex.log c), ?_⟩
    rw [sq, ← Complex.exp_add]
    have h1 : (1 / 2 : ℂ) * Complex.log c + (1 / 2 : ℂ) * Complex.log c = Complex.log c := by ring
    rw [h1, Complex.exp_log hc]

private theorem complexCheb_bernstein_5_4 {w : ℂ}
    (hw : ‖w‖ ^ 2 + ‖w ^ 2 - 1‖ ≤ 881 / 800) (n : ℕ) :
    ‖complexChebEval n w‖ ≤ (5 / 4 : ℝ) ^ n := by
  obtain ⟨s, hs⟩ := complex_exists_sq_eq (w ^ 2 - 1)
  let u : ℂ := w + s
  let v : ℂ := w - s
  have huv : u * v = 1 := by dsimp [u, v]; linear_combination -hs
  have hsum : u + v = 2 * w := by dsimp [u, v]; ring
  have hs_norm : ‖s‖ ^ 2 = ‖w ^ 2 - 1‖ := by rw [← norm_pow, hs]
  have hpara : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (‖w‖ ^ 2 + ‖s‖ ^ 2) := by
    dsimp [u, v]
    have h1 := parallelogram_law_with_norm (𝕜 := ℝ) w s
    nlinarith
  have hsum_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 881 / 400 := by linarith
  have hprod_sq : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 1 := by
    calc ‖u‖ ^ 2 * ‖v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by ring
      _ = ‖u * v‖ ^ 2 := by rw [norm_mul]
      _ = 1 := by rw [huv, norm_one, one_pow]
  have hu_le : ‖u‖ ≤ 5 / 4 := by
    have hfac : 0 ≤ (25 / 16 - ‖u‖ ^ 2) * (25 / 16 - ‖v‖ ^ 2) := by nlinarith
    have hu_sq : ‖u‖ ^ 2 ≤ 25 / 16 := by
      by_contra hlt; push_neg at hlt
      have hv_sq : ‖v‖ ^ 2 < 25 / 16 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg u]
  have hv_le : ‖v‖ ≤ 5 / 4 := by
    have hfac : 0 ≤ (25 / 16 - ‖u‖ ^ 2) * (25 / 16 - ‖v‖ ^ 2) := by nlinarith
    have hv_sq : ‖v‖ ^ 2 ≤ 25 / 16 := by
      by_contra hlt; push_neg at hlt
      have hu_sq : ‖u‖ ^ 2 < 25 / 16 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg v]
  rw [complexChebEval_two_roots huv hsum, norm_div, Complex.norm_ofNat]
  have huP := pow_le_pow_left₀ (norm_nonneg u) hu_le n
  have hvP := pow_le_pow_left₀ (norm_nonneg v) hv_le n
  have htri := norm_add_le (u ^ n) (v ^ n)
  rw [norm_pow, norm_pow] at htri
  linarith

private theorem bernstein_ellipse_of_rect {w : ℂ}
    (hx : |w.re| ≤ 1005 / 1000) (hy : |w.im| ≤ 1 / 30) :
    ‖w‖ ^ 2 + ‖w ^ 2 - 1‖ ≤ 881 / 800 := by
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw2 : w ^ 2 - 1 = (((w.re ^ 2 - 1 - w.im ^ 2 : ℝ) : ℂ) + ((2 * w.re * w.im : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [sq] <;> ring
  have hnorm_w2 : ‖w ^ 2 - 1‖ ≤ |w.re ^ 2 - 1| + w.im ^ 2 + 2 * |w.re| * |w.im| := by
    rw [hw2]
    have h1 := norm_add_le ((w.re ^ 2 - 1 - w.im ^ 2 : ℝ) : ℂ) (((2 * w.re * w.im : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have h2 := abs_sub (w.re ^ 2 - 1) (w.im ^ 2)
    rw [abs_of_nonneg (sq_nonneg w.im)] at h2
    linarith
  have habs_x2 : w.re ^ 2 + |w.re ^ 2 - 1| ≤ 1021 / 1000 := by
    have hsq : w.re ^ 2 ≤ (1005 / 1000 : ℝ) ^ 2 := by nlinarith [abs_le.mp hx]
    by_cases h1 : w.re ^ 2 ≤ 1
    · rw [abs_of_nonpos (by linarith)]; linarith
    · push_neg at h1; rw [abs_of_pos (by linarith)]; linarith
  have hy2 : w.im ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by nlinarith [abs_le.mp hy]
  have hxy : 2 * |w.re| * |w.im| ≤ 2 * (1005 / 1000) * (1 / 30) := by
    have := mul_le_mul hx hy (abs_nonneg _) (by norm_num); linarith
  linarith

private theorem bernstein_ellipse_of_mid_rect {w : ℂ}
    (hx : |w.re| ≤ 9 / 10) (hy : |w.im| ≤ 1 / 11) :
    ‖w‖ ^ 2 + ‖w ^ 2 - 1‖ ≤ 881 / 800 := by
  have hx2 : w.re ^ 2 ≤ 81 / 100 := by nlinarith [abs_le.mp hx]
  have hy2 : w.im ^ 2 ≤ 1 / 121 := by nlinarith [abs_le.mp hy]
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let a : ℝ := 1 - w.re ^ 2 + w.im ^ 2
  let b : ℝ := 2 * w.re * w.im
  have ha_lo : 19 / 100 ≤ a := by dsimp [a]; nlinarith only [hx2, sq_nonneg w.im]
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha_lo
  have hw2_sq : ‖w ^ 2 - 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have hre : (w ^ 2 - 1).re = -a := by simp [sq, Complex.mul_re, a]; ring
    have him' : (w ^ 2 - 1).im = b := by simp [sq, Complex.mul_im, b]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him']; ring
  have hw2_le : ‖w ^ 2 - 1‖ ≤ a + b ^ 2 / (2 * a) := by
    have hrhs_nn : 0 ≤ a + b ^ 2 / (2 * a) := by positivity
    have hsq : ‖w ^ 2 - 1‖ ^ 2 ≤ (a + b ^ 2 / (2 * a)) ^ 2 := by
      rw [hw2_sq]
      have hne : a ≠ 0 := ha_pos.ne'
      have : (a + b ^ 2 / (2 * a)) ^ 2 - (a ^ 2 + b ^ 2) = (b ^ 2 / (2 * a)) ^ 2 := by
        field_simp [hne]; ring
      nlinarith only [this, sq_nonneg (b ^ 2 / (2 * a))]
    nlinarith only [hsq, hrhs_nn, norm_nonneg (w ^ 2 - 1)]
  have hfrac : b ^ 2 / (2 * a) ≤ 9 * w.im ^ 2 := by
    rw [div_le_iff₀ (by linarith only [ha_pos])]
    have hb2 : b ^ 2 = 4 * w.re ^ 2 * w.im ^ 2 := by dsimp [b]; ring
    rw [hb2]
    calc 4 * w.re ^ 2 * w.im ^ 2
        ≤ 4 * (81 / 100) * w.im ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by norm_num)) (sq_nonneg _)
      _ ≤ 9 * w.im ^ 2 * (2 * (19 / 100)) := by nlinarith only [sq_nonneg w.im]
      _ ≤ 9 * w.im ^ 2 * (2 * a) := by
          exact mul_le_mul_of_nonneg_left (by linarith [ha_lo]) (by positivity)
  have hsum_eq : w.re ^ 2 + w.im ^ 2 + a = 1 + 2 * w.im ^ 2 := by dsimp [a]; ring
  calc ‖w‖ ^ 2 + ‖w ^ 2 - 1‖
      ≤ (w.re ^ 2 + w.im ^ 2) + (a + b ^ 2 / (2 * a)) := by linarith only [hnorm_sq, hw2_le]
    _ = (w.re ^ 2 + w.im ^ 2 + a) + b ^ 2 / (2 * a) := by ring
    _ ≤ (1 + 2 * w.im ^ 2) + 9 * w.im ^ 2 := by linarith only [hsum_eq, hfrac]
    _ ≤ 881 / 800 := by linarith only [hy2]

private theorem bernstein_ellipse_of_small_Z {Z : ℂ}
    (hr0 : 0 < Z.re) (hr1 : Z.re ≤ 1 / 2) (him : |Z.im| ≤ Z.re / 10) :
    ‖2 * Z - 1‖ ^ 2 + ‖(2 * Z - 1) ^ 2 - 1‖ ≤ 881 / 800 := by
  let w : ℂ := 2 * Z - 1
  have hwx : w.re = 2 * Z.re - 1 := by simp [w]
  have hwy : w.im = 2 * Z.im := by simp [w]
  have hy_le : |w.im| ≤ Z.re / 5 := by
    rw [hwy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hnorm_sq : ‖w‖ ^ 2 = (2 * Z.re - 1) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwx]; ring
  let a : ℝ := 4 * Z.re * (1 - Z.re) + w.im ^ 2
  let b : ℝ := 2 * (2 * Z.re - 1) * w.im
  have ha_lo : 2 * Z.re ≤ a := by
    have : 2 * Z.re ≤ 4 * Z.re * (1 - Z.re) := by nlinarith
    dsimp [a]; nlinarith [sq_nonneg w.im]
  have ha_pos : 0 < a := by linarith
  have hw2_sq : ‖w ^ 2 - 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have hre : (w ^ 2 - 1).re = -a := by simp [sq, Complex.mul_re, hwx, a]; ring
    have him' : (w ^ 2 - 1).im = b := by simp [sq, Complex.mul_im, hwx, b]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him']; ring
  have hw2_le : ‖w ^ 2 - 1‖ ≤ a + b ^ 2 / (2 * a) := by
    have hrhs_nn : 0 ≤ a + b ^ 2 / (2 * a) := by positivity
    have hsq : ‖w ^ 2 - 1‖ ^ 2 ≤ (a + b ^ 2 / (2 * a)) ^ 2 := by
      rw [hw2_sq]
      have hne : a ≠ 0 := ha_pos.ne'
      have : (a + b ^ 2 / (2 * a)) ^ 2 - (a ^ 2 + b ^ 2) = (b ^ 2 / (2 * a)) ^ 2 := by
        field_simp [hne]; ring
      nlinarith [sq_nonneg (b ^ 2 / (2 * a))]
    nlinarith [norm_nonneg (w ^ 2 - 1)]
  have hb2_le : b ^ 2 ≤ 4 * w.im ^ 2 := by
    have h2r : (2 * Z.re - 1) ^ 2 ≤ 1 := by nlinarith
    dsimp [b]; nlinarith [sq_nonneg w.im]
  have hy2_le : w.im ^ 2 ≤ Z.re ^ 2 / 25 := by nlinarith [abs_le.mp hy_le]
  have hfrac : b ^ 2 / (2 * a) ≤ 1 / 50 := by
    rw [div_le_iff₀ (by linarith only [ha_pos])]
    calc b ^ 2 ≤ 4 * w.im ^ 2 := hb2_le
      _ ≤ 4 * (Z.re ^ 2 / 25) := by linarith only [hy2_le]
      _ ≤ (4 / 50) * Z.re := by nlinarith only [hr0, hr1]
      _ = (1 / 25) * (2 * Z.re) := by ring
      _ ≤ (1 / 25) * a := mul_le_mul_of_nonneg_left ha_lo (by norm_num)
      _ = (1 / 50) * (2 * a) := by ring
  have hsum_eq : (2 * Z.re - 1) ^ 2 + w.im ^ 2 + a = 1 + 2 * w.im ^ 2 := by dsimp [a]; ring
  have hy2_num : w.im ^ 2 ≤ 1 / 100 := by nlinarith only [hy2_le, hr0, hr1]
  change ‖w‖ ^ 2 + ‖w ^ 2 - 1‖ ≤ 881 / 800
  calc ‖w‖ ^ 2 + ‖w ^ 2 - 1‖
      ≤ ((2 * Z.re - 1) ^ 2 + w.im ^ 2) + (a + b ^ 2 / (2 * a)) := by linarith only [hnorm_sq, hw2_le]
    _ = ((2 * Z.re - 1) ^ 2 + w.im ^ 2 + a) + b ^ 2 / (2 * a) := by ring
    _ ≤ (1 + 2 * w.im ^ 2) + 1 / 50 := by linarith only [hsum_eq, hfrac]
    _ ≤ 881 / 800 := by linarith only [hy2_num]

private def chebBern54Weight (n : ℕ) : ℚ := |newCoefficients.getD n 0| * (5 / 4 : ℚ) ^ n
private def chebDerivBern54Weight (n : ℕ) : ℚ := |BInt256.newDerivCoeffs.getD n 0| * (5 / 4 : ℚ) ^ n

set_option maxRecDepth 10000 in
private theorem chebBern54Weight_cap : (Finset.range 96).sum chebBern54Weight ≤ 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem chebDerivBern54Weight_cap : (Finset.range 95).sum chebDerivBern54Weight ≤ 18 := by
  decide +kernel

private theorem complexCenterPoly_deriv_eq (Z : ℂ) :
    deriv complexCenterPolynomial Z =
      (Finset.range 95).sum fun j =>
        ((BInt256.newDerivCoeffs.getD j 0 : ℝ) : ℂ) * complexChebEval j (2 * Z - 1) := by
  let f : ℂ → ℂ := deriv complexCenterPolynomial
  let g : ℂ → ℂ := fun w =>
    (Finset.range 95).sum fun j =>
      ((BInt256.newDerivCoeffs.getD j 0 : ℝ) : ℂ) * complexChebEval j (2 * w - 1)
  have hf : AnalyticOnNhd ℂ f univ := fun z _ => (complexCenterPolynomial_analytic z).deriv
  have hg : AnalyticOnNhd ℂ g univ := by
    intro z _
    apply Finset.analyticAt_sum
    intro j _
    have ha : AnalyticAt ℂ (fun x : ℂ => 2 * x - 1) z :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    exact analyticAt_const.mul ((complexChebEval_analytic j (2 * z - 1)).comp (f := fun x : ℂ => 2 * x - 1) ha)
  have hreal : ∀ r : ℝ, f (r : ℂ) = g (r : ℂ) := by
    intro r
    have h1 : f (r : ℂ) = ((deriv (centerPolynomial newCoefficients) r : ℝ) : ℂ) := by
      have hc := (complexCenterPolynomial_analytic (r : ℂ)).differentiableAt.hasDerivAt
      have hline : HasFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM r := Complex.ofRealCLM.hasFDerivAt
      have ha : HasDerivAt (fun x : ℝ => complexCenterPolynomial (x : ℂ)) (f (r : ℂ)) r := by
        simpa [f] using ((hc.hasFDerivAt.restrictScalars ℝ).comp r hline).hasDerivAt
      have hb : HasDerivAt (fun x : ℝ => (centerPolynomial newCoefficients x : ℂ))
          ((deriv (centerPolynomial newCoefficients) r : ℝ) : ℂ) r := by
        simpa using HasFDerivAt.comp_hasDerivAt r
          (Complex.ofRealCLM.hasFDerivAt (x := centerPolynomial newCoefficients r))
          (centerPolynomial_hasDerivAt newCoefficients r).differentiableAt.hasDerivAt
      have hfun : (fun x : ℝ => complexCenterPolynomial (x : ℂ)) =
          (fun x : ℝ => (centerPolynomial newCoefficients x : ℂ)) :=
        funext complexCenterPolynomial_real
      rw [hfun] at ha
      exact ha.unique hb
    rw [h1, BInt256.deriv_centerPoly_eq_newDerivCoeffs r]
    dsimp [g]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [← complexChebEval_real]
    push_cast; rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, h0V, hVU⟩ := hU
    rw [Metric.isOpen_iff] at hVopen
    obtain ⟨ε, hε, hball⟩ := hVopen 0 h0V
    refine ⟨((ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hreal (ε / 2)⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact div_ne_zero hε.ne' (by norm_num)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (mem_univ 0) hfreq (mem_univ Z)

private theorem complexCenterPoly_bernstein_bounds {Z : ℂ}
    (hW : ‖2 * Z - 1‖ ^ 2 + ‖(2 * Z - 1) ^ 2 - 1‖ ≤ 881 / 800) :
    ‖complexCenterPolynomial Z‖ ≤ 4 ∧ ‖deriv complexCenterPolynomial Z‖ ≤ 18 := by
  constructor
  · unfold complexCenterPolynomial
    rw [show newCoefficients.length = 96 by decide]
    have hC : (Finset.range 96).sum (fun n => (chebBern54Weight n : ℝ)) ≤ 4 := by
      exact_mod_cast chebBern54Weight_cap
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hC)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwt : (chebBern54Weight n : ℝ) = |(newCoefficients.getD n 0 : ℝ)| * (5 / 4 : ℝ) ^ n := by
      unfold chebBern54Weight; push_cast; rfl
    rw [hwt]
    exact mul_le_mul_of_nonneg_left (complexCheb_bernstein_5_4 hW n) (abs_nonneg _)
  · rw [complexCenterPoly_deriv_eq Z]
    have hC : (Finset.range 95).sum (fun n => (chebDerivBern54Weight n : ℝ)) ≤ 18 := by
      exact_mod_cast chebDerivBern54Weight_cap
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hC)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwt : (chebDerivBern54Weight n : ℝ) = |(BInt256.newDerivCoeffs.getD n 0 : ℝ)| * (5 / 4 : ℝ) ^ n := by
      unfold chebDerivBern54Weight; push_cast; rfl
    rw [hwt]
    exact mul_le_mul_of_nonneg_left (complexCheb_bernstein_5_4 hW n) (abs_nonneg _)

/-! ### Part 2: Tight `Complex.arg` bound (`6/5`) and `complexNewCenter` derivative formula -/

private theorem abs_arcsin_le_six_fifths_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.arcsin u| ≤ (6 / 5) * |u| := by
  have h1 : Real.arcsin |u| ≤ (6 / 5) * |u| := by
    have hle1 : (6 / 5) * |u| ≤ Real.pi / 2 := by linarith [Real.pi_gt_d2]
    have hsin : |u| ≤ Real.sin ((6 / 5) * |u|) := by
      by_cases h0 : u = 0
      · simp [h0]
      · have hpos : 0 < (6 / 5 : ℝ) * |u| := by positivity
        have hlt := Real.sin_gt_sub_cube hpos (by linarith)
        have hcube : ((6 / 5) * |u|) ^ 3 / 4 ≤ (1 / 5) * |u| := by
          have hu2 : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hu]
          have : ((6 / 5) * |u|) ^ 3 / 4 = (54 / 125) * |u| * |u| ^ 2 := by ring
          nlinarith [abs_nonneg u]
        linarith
    calc Real.arcsin |u| ≤ Real.arcsin (Real.sin ((6 / 5) * |u|)) := Real.arcsin_le_arcsin hsin
      _ = (6 / 5) * |u| := Real.arcsin_sin (by linarith [abs_nonneg u]) hle1
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h1 ⊢
    rw [abs_of_nonneg (Real.arcsin_nonneg.mpr h0)]; exact h1
  · rw [abs_of_neg h0] at h1 ⊢
    rw [show Real.arcsin u = -Real.arcsin (-u) by rw [Real.arcsin_neg, neg_neg],
      abs_neg, abs_of_nonneg (Real.arcsin_nonneg.mpr (by linarith))]
    exact h1

private theorem abs_complex_arg_le {w : ℂ} {c : ℝ}
    (hre : 0 < w.re) (hc : c ≤ 1 / 2) (hratio : |w.im| ≤ c * w.re) :
    |Complex.arg w| ≤ (6 / 5) * c := by
  rw [Complex.arg_of_re_nonneg hre.le]
  have hwn : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le hre hwn
  have hdiv : |w.im / ‖w‖| ≤ c := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |w.im| ≤ c * w.re := hratio
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_left hwn (by
        have : 0 ≤ c * w.re := (abs_nonneg w.im).trans hratio
        exact nonneg_of_mul_nonneg_left this hre)
  exact (abs_arcsin_le_six_fifths_mul (hdiv.trans hc)).trans (by linarith)

private theorem deriv_complexNewCenter_formula {z : ℂ}
    (ha : complexCenterArg z ∈ Complex.slitPlane)
    (hn : 1 - Complex.log (complexCenterArg z) ≠ 0) :
    deriv complexNewCenter z =
      (1 - z / (Real.pi : ℂ)) *
        (1 - complexCenterZ z * complexCenterPolynomial (complexCenterZ z) -
          complexCenterZ z ^ 2 *
            (complexCenterPolynomial (complexCenterZ z) +
              complexCenterZ z * deriv complexCenterPolynomial (complexCenterZ z))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hA_ne : complexCenterA z ≠ 0 := by
    intro h0
    have : complexCenterArg z = 0 := by unfold complexCenterArg; rw [h0]; simp
    rw [this] at ha
    exact Complex.zero_not_mem_slitPlane ha
  have hA : HasDerivAt complexCenterA (1 - z / (Real.pi : ℂ)) z := by
    have h1 := (hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const (2 * (Real.pi : ℂ))))
    exact h1.congr_deriv (by field_simp [hpi]; ring)
  have hArg : HasDerivAt complexCenterArg ((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) z := by
    have h1 := ((hasDerivAt_const z (2 : ℂ)).mul hA).div_const (Real.pi : ℂ)
    exact h1.congr_deriv (by ring)
  have hLog : HasDerivAt (fun w => Complex.log (complexCenterArg w))
      (((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) / complexCenterArg z) z :=
    hArg.clog ha
  have hDen : HasDerivAt (fun w => 1 - Complex.log (complexCenterArg w))
      (-(((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) / complexCenterArg z)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).sub hLog
  have hZ : HasDerivAt complexCenterZ
      (complexCenterZ z ^ 2 * ((1 - z / (Real.pi : ℂ)) / complexCenterA z)) z := by
    have h1 := hDen.inv hn
    unfold complexCenterZ
    refine h1.congr_deriv ?_
    unfold complexCenterArg at hn ⊢
    have hArg_ne : (2 * complexCenterA z / (Real.pi : ℂ)) ≠ 0 := by
      intro h0; exact Complex.zero_not_mem_slitPlane (h0 ▸ ha)
    rw [inv_pow]
    field_simp [hpi, hA_ne, hn, hArg_ne]
    ring
  have hP : HasDerivAt (fun w => complexCenterPolynomial (complexCenterZ w))
      (deriv complexCenterPolynomial (complexCenterZ z) *
        (complexCenterZ z ^ 2 * ((1 - z / (Real.pi : ℂ)) / complexCenterA z))) z :=
    ((complexCenterPolynomial_analytic (complexCenterZ z)).differentiableAt.hasDerivAt).comp z hZ
  have hZP : HasDerivAt (fun w => complexCenterZ w * complexCenterPolynomial (complexCenterZ w))
      ((complexCenterZ z ^ 2 * ((1 - z / (Real.pi : ℂ)) / complexCenterA z)) *
        complexCenterPolynomial (complexCenterZ z) +
        complexCenterZ z * (deriv complexCenterPolynomial (complexCenterZ z) *
          (complexCenterZ z ^ 2 * ((1 - z / (Real.pi : ℂ)) / complexCenterA z)))) z :=
    hZ.mul hP
  have hAll := hA.mul ((hasDerivAt_const z (1 : ℂ)).sub hZP)
  change deriv (fun w => complexCenterA w * (1 - complexCenterZ w * complexCenterPolynomial (complexCenterZ w))) z = _
  rw [hAll.deriv]
  field_simp [hA_ne]
  ring

/-! ### Part 3: Small Modular Strip Lemmas for `complexCenterArg` and `complexNewCenter` -/

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h16 := Real.exp_bound_div_one_sub_of_interval (x := (1 / 6 : ℝ)) (by norm_num) (by norm_num)
  have h16' : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := h16.trans (by norm_num)
  have heq6 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [heq6]
  calc (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_nonneg _) h16' 6
    _ ≤ 3 := by norm_num

/-- Admissible strip condition for a complex point `z`. -/
def AdmissibleStrip (z : ℂ) : Prop :=
  0 < z.re ∧ z.re ≤ Real.pi + 1 / 20 ∧
  |z.im| ≤ z.re / 6 ∧ |z.im| ≤ 1 / 60 ∧
  (1 / 100 < z.re → z.re ≤ 1 / 2 → |z.im| ≤ z.re / 16)

private theorem complexCenterA_re_im (z : ℂ) :
    (complexCenterA z).re = z.re - (z.re ^ 2 - z.im ^ 2) / (2 * Real.pi) ∧
    (complexCenterA z).im = z.im * (1 - z.re / Real.pi) := by
  unfold complexCenterA
  have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rw [h2pi, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.div_ofReal_im]; ring
  · rw [h2pi, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.div_ofReal_im]; ring

private theorem complexCenterArg_re_im (z : ℂ) :
    (complexCenterArg z).re = (2 / Real.pi) * (complexCenterA z).re ∧
    (complexCenterArg z).im = (2 / Real.pi) * (complexCenterA z).im := by
  unfold complexCenterArg
  constructor
  · rw [Complex.div_ofReal_re, Complex.mul_re]; simp; ring
  · rw [Complex.div_ofReal_im, Complex.mul_im]; simp; ring

private theorem complexCenterArg_eq_one_sub_sq (z : ℂ) :
    complexCenterArg z = 1 - (z - (Real.pi : ℂ)) ^ 2 / ((Real.pi : ℂ) ^ 2) := by
  unfold complexCenterArg complexCenterA
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hpi_c]; ring

private theorem complexArg_basic {z : ℂ} (hz : AdmissibleStrip z) :
    0 < (complexCenterArg z).re ∧
    |(complexCenterArg z).im| ≤ 1 / 90 ∧
    ‖complexCenterArg z‖ ≤ 1001 / 1000 ∧
    |(complexCenterArg z).im| ≤ (9 / 4) * |z.im| / z.re * (complexCenterArg z).re := by
  rcases hz with ⟨hx0, hxpi, hy1, hy2, _⟩
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  obtain ⟨hA_re, hA_im⟩ := complexCenterA_re_im z
  obtain ⟨hArg_re, hArg_im⟩ := complexCenterArg_re_im z
  have hA_lo : (4 / 9 : ℝ) * z.re ≤ (complexCenterA z).re := by
    rw [hA_re]
    have hfrac : z.re / (2 * Real.pi) ≤ 5 / 9 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hsq : z.re ^ 2 / (2 * Real.pi) ≤ (5 / 9) * z.re := by
      calc z.re ^ 2 / (2 * Real.pi) = z.re * (z.re / (2 * Real.pi)) := by ring
        _ ≤ z.re * (5 / 9) := mul_le_mul_of_nonneg_left hfrac hx0.le
        _ = (5 / 9) * z.re := by ring
    have hy_nn : 0 ≤ z.im ^ 2 / (2 * Real.pi) := by positivity
    linarith [show (z.re ^ 2 - z.im ^ 2) / (2 * Real.pi) =
      z.re ^ 2 / (2 * Real.pi) - z.im ^ 2 / (2 * Real.pi) by ring]
  have hArg_re_pos : 0 < (complexCenterArg z).re := by
    rw [hArg_re]; exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hA_lo)
  have h1x : |1 - z.re / Real.pi| ≤ 1 := by
    rw [abs_le]
    have hpos : 0 ≤ z.re / Real.pi := by positivity
    have hle : z.re / Real.pi ≤ 2 := by rw [div_le_iff₀ hpi_pos]; linarith
    constructor <;> linarith
  have harg_im_90 : |(complexCenterArg z).im| ≤ 1 / 90 := by
    rw [hArg_im, hA_im, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have h2pi : 2 / Real.pi ≤ 2 / 3 := by rw [div_le_iff₀ hpi_pos]; linarith
    have h1 : |z.im| * |1 - z.re / Real.pi| ≤ 1 / 60 := by
      calc _ ≤ (1 / 60) * 1 := mul_le_mul hy2 h1x (abs_nonneg _) (by norm_num)
        _ = 1 / 60 := mul_one _
    exact (mul_le_mul h2pi h1 (by positivity) (by norm_num)).trans (by norm_num)
  have hArg_norm : ‖complexCenterArg z‖ ≤ 1001 / 1000 := by
    have hsq_re : ((z - (Real.pi : ℂ)) ^ 2).re = (z.re - Real.pi) ^ 2 - z.im ^ 2 := by
      simp [sq, Complex.mul_re]
    have harg_re_hi : (complexCenterArg z).re ≤ 1 + (1 / 60 : ℝ) ^ 2 / Real.pi ^ 2 := by
      rw [complexCenterArg_eq_one_sub_sq, Complex.sub_re, Complex.one_re,
        show ((Real.pi : ℂ) ^ 2) = ((Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, hsq_re]
      have hy2' : z.im ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by have := abs_le.mp hy2; nlinarith only [this.1, this.2]
      have hdiv : -((1 / 60 : ℝ) ^ 2 / Real.pi ^ 2) ≤ ((z.re - Real.pi) ^ 2 - z.im ^ 2) / Real.pi ^ 2 := by
        rw [← neg_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg Real.pi)
        nlinarith only [hy2', sq_nonneg (z.re - Real.pi)]
      linarith
    have hre_cap : (complexCenterArg z).re ≤ 10001 / 10000 := by
      have h1 : (1 / 60 : ℝ) ^ 2 / Real.pi ^ 2 ≤ 1 / 10000 := by
        rw [div_le_iff₀ (sq_pos_of_pos hpi_pos)]; nlinarith only [hpi_gt]
      linarith
    have hnorm_sq : ‖complexCenterArg z‖ ^ 2 = (complexCenterArg z).re ^ 2 + (complexCenterArg z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : (complexCenterArg z).re ^ 2 ≤ (10001 / 10000 : ℝ) ^ 2 := by
      nlinarith only [hArg_re_pos, hre_cap]
    have h2 : (complexCenterArg z).im ^ 2 ≤ (1 / 90 : ℝ) ^ 2 := by
      have := abs_le.mp harg_im_90; nlinarith only [this.1, this.2]
    nlinarith only [hnorm_sq, h1, h2, norm_nonneg (complexCenterArg z)]
  have hArg_im_ratio : |(complexCenterArg z).im| ≤ (9 / 4) * |z.im| / z.re * (complexCenterArg z).re := by
    rw [hArg_im, hArg_re, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), hA_im, abs_mul]
    have h1 : |z.im| * |1 - z.re / Real.pi| ≤ |z.im| := by
      calc _ ≤ |z.im| * 1 := mul_le_mul_of_nonneg_left h1x (abs_nonneg _)
        _ = |z.im| := mul_one _
    have h2 : |z.im| ≤ (9 / 4) * |z.im| / z.re * (complexCenterA z).re := by
      have hmul : |z.im| * z.re ≤ (9 / 4) * |z.im| * (complexCenterA z).re := by
        have := mul_le_mul_of_nonneg_left hA_lo (abs_nonneg z.im); linarith
      calc |z.im| = |z.im| * z.re / z.re := by field_simp [hx0.ne']
        _ ≤ ((9 / 4) * |z.im| * (complexCenterA z).re) / z.re := div_le_div_of_nonneg_right hmul hx0.le
        _ = (9 / 4) * |z.im| / z.re * (complexCenterA z).re := by ring
    nlinarith [show (0 : ℝ) < 2 / Real.pi by positivity]
  exact ⟨hArg_re_pos, harg_im_90, hArg_norm, hArg_im_ratio⟩

private theorem complexArg_regions {z : ℂ} (hz : AdmissibleStrip z) :
    (z.re ≤ 1 / 100 → ‖complexCenterArg z‖ ≤ 1 / 100) ∧
    (z.re ≤ 1 / 2 → ‖complexCenterArg z‖ ≤ 1 / 3) ∧
    (z.re ≤ 2 → ‖complexCenterArg z‖ ≤ 9 / 10) ∧
    (1 / 2 ≤ z.re → (1 / 4 : ℝ) ≤ (complexCenterArg z).re) ∧
    (2 ≤ z.re → (3 / 4 : ℝ) ≤ (complexCenterArg z).re ∧ |(complexCenterArg z).im| ≤ 1 / 220) := by
  obtain ⟨hArg_re_pos, harg_im_90, _, _⟩ := complexArg_basic hz
  rcases hz with ⟨hx0, hxpi, hy1, hy2, _⟩
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  obtain ⟨hA_re, hA_im⟩ := complexCenterA_re_im z
  obtain ⟨hArg_re, hArg_im⟩ := complexCenterArg_re_im z
  have hsq_re : ((z - (Real.pi : ℂ)) ^ 2).re = (z.re - Real.pi) ^ 2 - z.im ^ 2 := by
    simp [sq, Complex.mul_re]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hxsmall
    have hz_norm : ‖z‖ ≤ 1 / 90 := by
      have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : z.im ^ 2 ≤ (z.re / 6) ^ 2 := by have := abs_le.mp hy1; nlinarith only [this.1, this.2]
      nlinarith only [h1, h2, hx0, hxsmall, norm_nonneg z]
    have h1z : ‖(1 : ℂ) - z / (2 * (Real.pi : ℂ))‖ ≤ 11 / 10 := by
      refine (norm_sub_le 1 _).trans ?_
      rw [norm_one, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpi_pos]
      have : ‖z‖ / (2 * Real.pi) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith [hz_norm, hpi_gt]
      linarith
    unfold complexCenterArg complexCenterA
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi_pos]
    have hprod : 2 * (‖z‖ * ‖(1 : ℂ) - z / (2 * (Real.pi : ℂ))‖) ≤ 22 / 900 := by
      have := mul_le_mul hz_norm h1z (norm_nonneg _) (by norm_num); linarith
    rw [div_le_iff₀ hpi_pos]; linarith [hprod, hpi_gt]
  · intro hxhalf
    have hre_hi : (complexCenterArg z).re ≤ 31 / 100 := by
      rw [complexCenterArg_eq_one_sub_sq, Complex.sub_re, Complex.one_re,
        show ((Real.pi : ℂ) ^ 2) = ((Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, hsq_re]
      have h1 : (264 / 100 : ℝ) ^ 2 ≤ (z.re - Real.pi) ^ 2 := by nlinarith only [hxhalf, hpi_gt]
      have h2 : z.im ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by have := abs_le.mp hy2; nlinarith only [this.1, this.2]
      have hpi2 : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := by nlinarith only [hpi_lt, hpi_pos]
      have h3 : (69 / 100 : ℝ) ≤ ((z.re - Real.pi) ^ 2 - z.im ^ 2) / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpi_pos)]; nlinarith only [h1, h2, hpi2]
      linarith
    have hnorm_sq : ‖complexCenterArg z‖ ^ 2 = (complexCenterArg z).re ^ 2 + (complexCenterArg z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : (complexCenterArg z).re ^ 2 ≤ (31 / 100 : ℝ) ^ 2 := by nlinarith only [hArg_re_pos, hre_hi]
    have h2 : (complexCenterArg z).im ^ 2 ≤ (1 / 90 : ℝ) ^ 2 := by
      have := abs_le.mp harg_im_90; nlinarith only [this.1, this.2]
    nlinarith only [hnorm_sq, h1, h2, norm_nonneg (complexCenterArg z)]
  · intro hx2
    have hre_hi : (complexCenterArg z).re ≤ 88 / 100 := by
      rw [complexCenterArg_eq_one_sub_sq, Complex.sub_re, Complex.one_re,
        show ((Real.pi : ℂ) ^ 2) = ((Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, hsq_re]
      have h1 : (114 / 100 : ℝ) ^ 2 ≤ (z.re - Real.pi) ^ 2 := by nlinarith only [hx2, hpi_gt]
      have h2 : z.im ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by have := abs_le.mp hy2; nlinarith only [this.1, this.2]
      have h3 : (12 / 100 : ℝ) ≤ ((z.re - Real.pi) ^ 2 - z.im ^ 2) / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpi_pos)]; nlinarith only [h1, h2, hpi_lt, hpi_pos]
      linarith
    have hnorm_sq : ‖complexCenterArg z‖ ^ 2 = (complexCenterArg z).re ^ 2 + (complexCenterArg z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : (complexCenterArg z).re ^ 2 ≤ (88 / 100 : ℝ) ^ 2 := by nlinarith only [hArg_re_pos, hre_hi]
    have h2 : (complexCenterArg z).im ^ 2 ≤ (1 / 90 : ℝ) ^ 2 := by
      have := abs_le.mp harg_im_90; nlinarith only [this.1, this.2]
    nlinarith only [hnorm_sq, h1, h2, norm_nonneg (complexCenterArg z)]
  · intro hxge
    rw [hArg_re]
    have hA_exact : (9 / 20 : ℝ) ≤ (complexCenterA z).re := by
      rw [hA_re]
      have hdiff : (z.re - z.re ^ 2 / (2 * Real.pi)) - (1 / 2 - (1 / 4) / (2 * Real.pi)) =
          (z.re - 1 / 2) * (1 - (z.re + 1 / 2) / (2 * Real.pi)) := by ring
      have hfac : 0 ≤ 1 - (z.re + 1 / 2) / (2 * Real.pi) := by
        have : (z.re + 1 / 2) / (2 * Real.pi) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have h4 : (1 / 4 : ℝ) / (2 * Real.pi) ≤ 1 / 20 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hy_nn : 0 ≤ z.im ^ 2 / (2 * Real.pi) := by positivity
      linarith [show (z.re ^ 2 - z.im ^ 2) / (2 * Real.pi) =
        z.re ^ 2 / (2 * Real.pi) - z.im ^ 2 / (2 * Real.pi) by ring,
        mul_nonneg (show (0 : ℝ) ≤ z.re - 1 / 2 by linarith) hfac]
    have h2pi_lo : (6 / 10 : ℝ) ≤ 2 / Real.pi := by rw [le_div_iff₀ hpi_pos]; linarith
    nlinarith
  · intro hx2
    constructor
    · rw [hArg_re]
      have hA_lo2 : (4 / 3 : ℝ) ≤ (complexCenterA z).re := by
        rw [hA_re]
        have hdiff : (z.re - z.re ^ 2 / (2 * Real.pi)) - (2 - 4 / (2 * Real.pi)) =
            (z.re - 2) * (1 - (z.re + 2) / (2 * Real.pi)) := by ring
        have hfac : 0 ≤ 1 - (z.re + 2) / (2 * Real.pi) := by
          have : (z.re + 2) / (2 * Real.pi) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have h4 : 4 / (2 * Real.pi) ≤ 2 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
        have hy_nn : 0 ≤ z.im ^ 2 / (2 * Real.pi) := by positivity
        linarith [show (z.re ^ 2 - z.im ^ 2) / (2 * Real.pi) =
          z.re ^ 2 / (2 * Real.pi) - z.im ^ 2 / (2 * Real.pi) by ring,
          mul_nonneg (show (0 : ℝ) ≤ z.re - 2 by linarith) hfac]
      have h2pi_lo : (3 / 5 : ℝ) ≤ 2 / Real.pi := by rw [le_div_iff₀ hpi_pos]; linarith
      nlinarith
    · rw [hArg_im, hA_im, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      have h1x' : |1 - z.re / Real.pi| ≤ 2 / 5 := by
        rw [abs_le]
        have hhi : z.re / Real.pi ≤ 11 / 10 := by rw [div_le_iff₀ hpi_pos]; linarith
        have hlo2 : 3 / 5 ≤ z.re / Real.pi := by rw [le_div_iff₀ hpi_pos]; linarith
        constructor <;> linarith
      have h2pi : 2 / Real.pi ≤ 2 / 3 := by rw [div_le_iff₀ hpi_pos]; linarith
      have h1 : |z.im| * |1 - z.re / Real.pi| ≤ (1 / 60) * (2 / 5) :=
        mul_le_mul hy2 h1x' (abs_nonneg _) (by norm_num)
      exact (mul_le_mul h2pi h1 (by positivity) (by norm_num)).trans (by norm_num)

private theorem complexZ_in_bernstein {z : ℂ} (hz : AdmissibleStrip z) :
    let Z := complexCenterZ z
    999 / 1000 ≤ (1 - Complex.log (complexCenterArg z)).re ∧
    ‖Z‖ ≤ 1000 / 999 ∧
    ‖2 * Z - 1‖ ^ 2 + ‖(2 * Z - 1) ^ 2 - 1‖ ≤ 881 / 800 := by
  obtain ⟨hArg_re, harg_im_90, hArg_norm, hArg_im_ratio⟩ := complexArg_basic hz
  obtain ⟨hArg_small, hArg_half, hArg_le2, hArg_gehalf, hArg_ge2⟩ := complexArg_regions hz
  rcases hz with ⟨hx0, _, hy1, _, hmid⟩
  have hArg_norm_pos : 0 < ‖complexCenterArg z‖ :=
    lt_of_lt_of_le hArg_re ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  set L := Complex.log (complexCenterArg z)
  have hL_re : L.re ≤ 1 / 1000 := by
    rw [Complex.log_re]
    have h1 := Real.log_le_log hArg_norm_pos hArg_norm
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000)
    linarith
  have hDen_re : 999 / 1000 ≤ (1 - L).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hDen_ne : 1 - L ≠ 0 := by intro h; rw [h, Complex.zero_re] at hDen_re; linarith
  set Z := complexCenterZ z
  have hZ_def : Z = (1 - L)⁻¹ := rfl
  have hZ_re : Z.re = (1 - L).re / Complex.normSq (1 - L) := by rw [hZ_def, Complex.inv_re]
  have hZ_im : Z.im = -(1 - L).im / Complex.normSq (1 - L) := by rw [hZ_def, Complex.inv_im]
  have hNS_pos : 0 < Complex.normSq (1 - L) := Complex.normSq_pos.mpr hDen_ne
  have hNS_ge : (1 - L).re ^ 2 ≤ Complex.normSq (1 - L) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (1 - L).im]
  have hZ_norm : ‖Z‖ ≤ 1000 / 999 := by
    rw [hZ_def, norm_inv]
    have h1 : 999 / 1000 ≤ ‖1 - L‖ := hDen_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h1)
  have hZre_pos : 0 < Z.re := by rw [hZ_re]; exact div_pos (by linarith) hNS_pos
  refine ⟨hDen_re, hZ_norm, ?_⟩
  by_cases hxsmall : z.re ≤ 1 / 100
  · have hL4 : L.re ≤ -4 := by
      rw [Complex.log_re]
      have h1 := Real.log_le_log hArg_norm_pos (hArg_small hxsmall)
      have he4 : Real.exp 4 ≤ 100 := by
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_nonneg _) exp_one_le_three 4).trans (by norm_num)
      have hlog100 : (4 : ℝ) ≤ Real.log 100 := by
        have := Real.log_le_log (Real.exp_pos 4) he4; rwa [Real.log_exp] at this
      rw [one_div, Real.log_inv] at h1; linarith
    have hDen5 : 5 ≤ (1 - L).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hrat : |(complexCenterArg z).im| ≤ (3 / 8) * (complexCenterArg z).re := by
      have h1 : |z.im| / z.re ≤ 1 / 6 := (div_le_iff₀ hx0).2 (by linarith)
      have h2 : (9 / 4) * |z.im| / z.re ≤ 3 / 8 := by
        rw [mul_div_assoc]; linarith
      exact hArg_im_ratio.trans (mul_le_mul_of_nonneg_right h2 hArg_re.le)
    have hLim : |L.im| ≤ 9 / 20 := by
      rw [Complex.log_im]; exact (abs_complex_arg_le hArg_re (by norm_num) hrat).trans (by norm_num)
    apply bernstein_ellipse_of_small_Z hZre_pos
    · rw [hZ_re, div_le_iff₀ hNS_pos]; nlinarith only [hDen5, hNS_ge]
    · rw [hZ_im, hZ_re, abs_div, abs_neg, abs_of_pos hNS_pos, Complex.sub_im, Complex.one_im,
        zero_sub, abs_neg, div_le_iff₀ hNS_pos]
      have hmul : (1 - L).re / Complex.normSq (1 - L) / 10 * Complex.normSq (1 - L) = (1 - L).re / 10 := by
        field_simp [hNS_pos.ne']; ring
      rw [hmul]; linarith
  · push_neg at hxsmall
    by_cases hxhalf : z.re ≤ 1 / 2
    · have hy16 := hmid hxsmall hxhalf
      have hL1 : L.re ≤ -1 := by
        rw [Complex.log_re]
        have h1 := Real.log_le_log hArg_norm_pos (hArg_half hxhalf)
        have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
          have := Real.log_le_log (Real.exp_pos 1) exp_one_le_three; rwa [Real.log_exp] at this
        rw [one_div, Real.log_inv] at h1; linarith
      have hDen2 : 2 ≤ (1 - L).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      have hrat : |(complexCenterArg z).im| ≤ (9 / 64) * (complexCenterArg z).re := by
        have h1 : |z.im| / z.re ≤ 1 / 16 := (div_le_iff₀ hx0).2 (by linarith)
        have h2 : (9 / 4) * |z.im| / z.re ≤ 9 / 64 := by
          rw [mul_div_assoc]; linarith
        exact hArg_im_ratio.trans (mul_le_mul_of_nonneg_right h2 hArg_re.le)
      have hLim : |L.im| ≤ 1 / 5 := by
        rw [Complex.log_im]; exact (abs_complex_arg_le hArg_re (by norm_num) hrat).trans (by norm_num)
      apply bernstein_ellipse_of_small_Z hZre_pos
      · rw [hZ_re, div_le_iff₀ hNS_pos]; nlinarith only [hDen2, hNS_ge]
      · rw [hZ_im, hZ_re, abs_div, abs_neg, abs_of_pos hNS_pos, Complex.sub_im, Complex.one_im,
          zero_sub, abs_neg, div_le_iff₀ hNS_pos]
        have hmul : (1 - L).re / Complex.normSq (1 - L) / 10 * Complex.normSq (1 - L) = (1 - L).re / 10 := by
          field_simp [hNS_pos.ne']; ring
        rw [hmul]; linarith
    · push_neg at hxhalf
      by_cases hx2 : z.re ≤ 2
      · have hDen_lo : 11 / 10 ≤ (1 - L).re := by
          simp only [Complex.sub_re, Complex.one_re, L, Complex.log_re]
          have h1 := Real.log_le_log hArg_norm_pos (hArg_le2 hx2)
          have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
          linarith
        have hArg_re_lo := hArg_gehalf hxhalf.le
        have hrat2 : |(complexCenterArg z).im| ≤ (2 / 45) * (complexCenterArg z).re := by linarith
        have hLim2 : |L.im| ≤ 4 / 75 := by
          rw [Complex.log_im]; exact (abs_complex_arg_le hArg_re (by norm_num) hrat2).trans (by norm_num)
        have hZre_hi : Z.re ≤ 10 / 11 := by rw [hZ_re, div_le_iff₀ hNS_pos]; nlinarith only [hDen_lo, hNS_ge]
        have hZre_lo : 1 / 20 ≤ Z.re := by
          have hL_lo : -3 ≤ L.re := by
            rw [Complex.log_re]
            have hlo : (1 / 4 : ℝ) ≤ ‖complexCenterArg z‖ :=
              hArg_re_lo.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
            have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hlo
            have h2 : Real.log (1 / 4 : ℝ) ≥ -3 := by
              rw [one_div, Real.log_inv]
              have h4e : (4 : ℝ) ≤ Real.exp 3 := by
                have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
                simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
              have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4e
              rw [Real.log_exp] at this; linarith
            linarith
          have hDen_hi : (1 - L).re ≤ 4 := by simp only [Complex.sub_re, Complex.one_re]; linarith
          have hNS_hi : Complex.normSq (1 - L) ≤ 17 := by
            rw [Complex.normSq_apply, Complex.sub_im, Complex.one_im, zero_sub, neg_mul_neg]
            have h1 : (1 - L).re * (1 - L).re ≤ 16 := by nlinarith only [hDen_lo, hDen_hi]
            have h2 : L.im * L.im ≤ 1 := by have := abs_le.mp hLim2; nlinarith only [this.1, this.2]
            linarith
          rw [hZ_re, le_div_iff₀ hNS_pos]; nlinarith only [hDen_lo, hNS_hi]
        have hZim2 : |Z.im| ≤ 1 / 22 := by
          rw [hZ_im, abs_div, abs_neg, abs_of_pos hNS_pos, Complex.sub_im, Complex.one_im,
            zero_sub, abs_neg, div_le_iff₀ hNS_pos]
          have hns : (11 / 10 : ℝ) ^ 2 ≤ Complex.normSq (1 - L) := by nlinarith only [hDen_lo, hNS_ge]
          nlinarith only [hLim2, hns]
        apply bernstein_ellipse_of_mid_rect
        · simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
            sub_zero, Complex.one_re]
          rw [abs_le]; constructor <;> linarith
        · simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
            add_zero, Complex.one_im, sub_zero]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      · push_neg at hx2
        obtain ⟨hre2, him2⟩ := hArg_ge2 hx2.le
        have hrat : |(complexCenterArg z).im| ≤ (1 / 160) * (complexCenterArg z).re := by linarith
        have hLim : |L.im| ≤ 1 / 120 := by
          rw [Complex.log_im]; exact (abs_complex_arg_le hArg_re (by norm_num) hrat).trans (by norm_num)
        have hZre_hi : Z.re ≤ 1000 / 999 :=
          ((le_abs_self _).trans (Complex.abs_re_le_norm Z)).trans hZ_norm
        have hZim_hi : |Z.im| ≤ 1 / 60 := by
          rw [hZ_im, abs_div, abs_neg, abs_of_pos hNS_pos, Complex.sub_im, Complex.one_im,
            zero_sub, abs_neg, div_le_iff₀ hNS_pos]
          have hns : (999 / 1000 : ℝ) ^ 2 ≤ Complex.normSq (1 - L) := by nlinarith only [hDen_re, hNS_ge]
          nlinarith only [hLim, hns]
        apply bernstein_ellipse_of_rect
        · simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
            sub_zero, Complex.one_re]
          rw [abs_le]; constructor <;> linarith
        · simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
            add_zero, Complex.one_im, sub_zero]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

private theorem complexProfile_strip_core {z : ℂ} (hz : AdmissibleStrip z) :
    AnalyticAt ℂ complexNewCenter z ∧
    ‖complexNewCenter z‖ ≤ 20 ∧
    ‖deriv complexNewCenter z‖ ≤ 30 ∧
    (z.re ≤ 1 / 100 → ‖deriv complexNewCenter z‖ ≤ 3) ∧
    (z.re ≤ 1 / 2 → ‖deriv complexNewCenter z‖ ≤ 7) ∧
    (5 / 2 ≤ z.re → ‖deriv complexNewCenter z‖ ≤ 7) := by
  obtain ⟨hArg_re, _, hArg_norm, _⟩ := complexArg_basic hz
  obtain ⟨hArg_small, hArg_half, _, _, _⟩ := complexArg_regions hz
  obtain ⟨hDen_re, hZ_norm, hW_ell⟩ := complexZ_in_bernstein hz
  rcases hz with ⟨hx0, hxpi, _, hy2, _⟩
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have hArg_slit : complexCenterArg z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hArg_re)
  have hArg_norm_pos : 0 < ‖complexCenterArg z‖ :=
    lt_of_lt_of_le hArg_re ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hDen_ne : 1 - Complex.log (complexCenterArg z) ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hDen_re; linarith
  obtain ⟨hP_bd, hPd_bd⟩ := complexCenterPoly_bernstein_bounds hW_ell
  have hAnal : AnalyticAt ℂ complexNewCenter z :=
    complexNewCenter_analyticAt_ofRegular hArg_slit hDen_ne
  set Z := complexCenterZ z
  have hA_norm : ‖complexCenterA z‖ ≤ 2 := by
    have hEqA : complexCenterA z = ((Real.pi : ℂ) / 2) * complexCenterArg z := by
      unfold complexCenterArg
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
      field_simp [hpi_c]; ring
    rw [hEqA, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi_pos, Complex.norm_ofNat]
    nlinarith [norm_nonneg (complexCenterArg z)]
  have hG_norm : ‖complexNewCenter z‖ ≤ 20 := by
    unfold complexNewCenter; rw [norm_mul]
    have h1 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z‖ ≤ 6 := by
      refine (norm_sub_le 1 _).trans ?_
      rw [norm_one, norm_mul]
      have := mul_le_mul hZ_norm hP_bd (norm_nonneg _) (by norm_num); linarith
    exact (mul_le_mul hA_norm h1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h1z_norm : ‖(1 : ℂ) - z / (Real.pi : ℂ)‖ ≤ 102 / 100 := by
    have hre : ((1 : ℂ) - z / (Real.pi : ℂ)).re = 1 - z.re / Real.pi := by
      rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have him : ((1 : ℂ) - z / (Real.pi : ℂ)).im = -z.im / Real.pi := by
      rw [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im]; ring
    have hre_abs : |1 - z.re / Real.pi| ≤ 1 := by
      rw [abs_le]
      have h1 : 0 ≤ z.re / Real.pi := by positivity
      have h2 : z.re / Real.pi ≤ 2 := by rw [div_le_iff₀ hpi_pos]; linarith
      constructor <;> linarith
    have him_abs : |-z.im / Real.pi| ≤ 1 / 100 := by
      rw [abs_div, abs_neg, abs_of_pos hpi_pos, div_le_iff₀ hpi_pos]; linarith
    have hsq : ‖(1 : ℂ) - z / (Real.pi : ℂ)‖ ^ 2 = (1 - z.re / Real.pi) ^ 2 + (-z.im / Real.pi) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have h1 : (1 - z.re / Real.pi) ^ 2 ≤ 1 := by
      have := abs_le.mp hre_abs; nlinarith only [this.1, this.2]
    have h2 : (-z.im / Real.pi) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have := abs_le.mp him_abs; nlinarith only [this.1, this.2]
    nlinarith only [hsq, h1, h2, norm_nonneg ((1 : ℂ) - z / (Real.pi : ℂ))]
  have hBr_gen : ‖(1 : ℂ) - Z * complexCenterPolynomial Z -
      Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 29 := by
    have h1 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z‖ ≤ 6 := by
      refine (norm_sub_le 1 _).trans ?_
      rw [norm_one, norm_mul]
      have := mul_le_mul hZ_norm hP_bd (norm_nonneg _) (by norm_num); linarith
    have h2 : ‖Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 23 := by
      rw [norm_mul, norm_pow]
      have hZ2 : ‖Z‖ ^ 2 ≤ (1000 / 999 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ_norm 2
      have hsum : ‖complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z‖ ≤ 22.1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have := mul_le_mul hZ_norm hPd_bd (norm_nonneg _) (by norm_num); linarith
      have := mul_le_mul hZ2 hsum (norm_nonneg _) (by positivity)
      linarith
    exact (norm_sub_le _ _).trans (by linarith)
  have hDer_gen : ‖deriv complexNewCenter z‖ ≤ 30 := by
    rw [deriv_complexNewCenter_formula hArg_slit hDen_ne, norm_mul]
    exact (mul_le_mul h1z_norm hBr_gen (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨hAnal, hG_norm, hDer_gen, ?_, ?_, ?_⟩
  · intro hxsmall
    have hL4 : (Complex.log (complexCenterArg z)).re ≤ -4 := by
      rw [Complex.log_re]
      have h1 := Real.log_le_log hArg_norm_pos (hArg_small hxsmall)
      have he4 : Real.exp 4 ≤ 100 := by
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_nonneg _) exp_one_le_three 4).trans (by norm_num)
      have hlog100 : (4 : ℝ) ≤ Real.log 100 := by
        have := Real.log_le_log (Real.exp_pos 4) he4; rwa [Real.log_exp] at this
      rw [one_div, Real.log_inv] at h1; linarith
    have hZ5 : ‖Z‖ ≤ 1 / 5 := by
      change ‖(1 - Complex.log (complexCenterArg z))⁻¹‖ ≤ 1 / 5
      rw [norm_inv]
      have h1 : 5 ≤ ‖1 - Complex.log (complexCenterArg z)‖ := by
        have hre : 5 ≤ (1 - Complex.log (complexCenterArg z)).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h1)
    rw [deriv_complexNewCenter_formula hArg_slit hDen_ne, norm_mul]
    have hBr5 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z -
        Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 5 / 2 := by
      have h1 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z‖ ≤ 9 / 5 := by
        refine (norm_sub_le 1 _).trans ?_
        rw [norm_one, norm_mul]
        have := mul_le_mul hZ5 hP_bd (norm_nonneg _) (by norm_num); linarith
      have h2 : ‖Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_pow]
        have hZ2 : ‖Z‖ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ5 2
        have hsum : ‖complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z‖ ≤ 8 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          have := mul_le_mul hZ5 hPd_bd (norm_nonneg _) (by norm_num); linarith
        exact (mul_le_mul hZ2 hsum (norm_nonneg _) (by positivity)).trans (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul h1z_norm hBr5 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro hxhalf
    have hL1 : (Complex.log (complexCenterArg z)).re ≤ -1 := by
      rw [Complex.log_re]
      have h1 := Real.log_le_log hArg_norm_pos (hArg_half hxhalf)
      have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
        have := Real.log_le_log (Real.exp_pos 1) exp_one_le_three; rwa [Real.log_exp] at this
      rw [one_div, Real.log_inv] at h1; linarith
    have hZ2b : ‖Z‖ ≤ 1 / 2 := by
      change ‖(1 - Complex.log (complexCenterArg z))⁻¹‖ ≤ 1 / 2
      rw [norm_inv]
      have h1 : 2 ≤ ‖1 - Complex.log (complexCenterArg z)‖ := by
        have hre : 2 ≤ (1 - Complex.log (complexCenterArg z)).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h1)
    rw [deriv_complexNewCenter_formula hArg_slit hDen_ne, norm_mul]
    have hBr2 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z -
        Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 27 / 4 := by
      have h1 : ‖(1 : ℂ) - Z * complexCenterPolynomial Z‖ ≤ 3 := by
        refine (norm_sub_le 1 _).trans ?_
        rw [norm_one, norm_mul]
        have := mul_le_mul hZ2b hP_bd (norm_nonneg _) (by norm_num); linarith
      have h2 : ‖Z ^ 2 * (complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z)‖ ≤ 15 / 4 := by
        rw [norm_mul, norm_pow]
        have hZ2 : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ2b 2
        have hsum : ‖complexCenterPolynomial Z + Z * deriv complexCenterPolynomial Z‖ ≤ 15 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          have := mul_le_mul hZ2b hPd_bd (norm_nonneg _) (by norm_num); linarith
        exact (mul_le_mul hZ2 hsum (norm_nonneg _) (by positivity)).trans (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul h1z_norm hBr2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro hx52
    have h1z_small : ‖(1 : ℂ) - z / (Real.pi : ℂ)‖ ≤ 23 / 100 := by
      have hre : ((1 : ℂ) - z / (Real.pi : ℂ)).re = 1 - z.re / Real.pi := by
        rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
      have him : ((1 : ℂ) - z / (Real.pi : ℂ)).im = -z.im / Real.pi := by
        rw [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im]; ring
      have hre_abs : |1 - z.re / Real.pi| ≤ 21 / 100 := by
        rw [abs_le]
        have h1 : 79 / 100 ≤ z.re / Real.pi := by rw [le_div_iff₀ hpi_pos]; linarith
        have h2 : z.re / Real.pi ≤ 102 / 100 := by rw [div_le_iff₀ hpi_pos]; linarith
        constructor <;> linarith
      have him_abs : |-z.im / Real.pi| ≤ 1 / 100 := by
        rw [abs_div, abs_neg, abs_of_pos hpi_pos, div_le_iff₀ hpi_pos]; linarith
      have hsq : ‖(1 : ℂ) - z / (Real.pi : ℂ)‖ ^ 2 = (1 - z.re / Real.pi) ^ 2 + (-z.im / Real.pi) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
      have h1 : (1 - z.re / Real.pi) ^ 2 ≤ (21 / 100 : ℝ) ^ 2 := by
        have := abs_le.mp hre_abs; nlinarith only [this.1, this.2]
      have h2 : (-z.im / Real.pi) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have := abs_le.mp him_abs; nlinarith only [this.1, this.2]
      nlinarith only [hsq, h1, h2, norm_nonneg ((1 : ℂ) - z / (Real.pi : ℂ))]
    rw [deriv_complexNewCenter_formula hArg_slit hDen_ne, norm_mul]
    exact (mul_le_mul h1z_small hBr_gen (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-! ### Part 4: Vertical MVT for `Im(complexNewCenter z)` and `Re(complexNewCenter z) ≥ -1` -/

private theorem complexNewCenter_vertical_diff {z : ℂ} (hz : AdmissibleStrip z)
    {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv complexNewCenter ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ C) :
    ‖complexNewCenter z - complexNewCenter (z.re : ℂ)‖ ≤ C * |z.im| := by
  let γ : ℝ → ℂ := fun t => (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I
  have hγ_strip : ∀ t ∈ Icc (0 : ℝ) 1, AdmissibleStrip (γ t) := by
    intro t ht
    rcases hz with ⟨hx0, hxpi, hy1, hy2, hmid⟩
    have hre : (γ t).re = z.re := by simp [γ]
    have him : (γ t).im = t * z.im := by simp [γ]
    have htabs : |t * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ = |z.im| := one_mul _
    exact ⟨by linarith, by linarith, by rw [hre, him]; linarith, by rw [him]; linarith,
      fun h1 h2 => by rw [hre, him]; exact htabs.trans (hmid (by linarith) (by linarith))⟩
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => complexNewCenter (γ s))
        (deriv complexNewCenter (γ t) * ((z.im : ℂ) * Complex.I)) t := by
    intro t ht
    have hG := (complexProfile_strip_core (hγ_strip t ht)).1.differentiableAt.hasDerivAt
    have hγd : HasDerivAt γ ((z.im : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s * z.im : ℝ) : ℂ)) (z.im : ℂ) t := by
        simpa [Complex.ofReal_mul] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (z.im : ℂ))
      simpa [γ] using (hasDerivAt_const t (z.re : ℂ)).add (h1.mul_const Complex.I)
    exact hG.comp t hγd
  have hmean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => complexNewCenter (γ s))
    (fun t ht => (hdiff t ht).differentiableAt)
    (fun t ht => by
      rw [(hdiff t ht).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC t ht) (abs_nonneg z.im))
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hγ1 : γ 1 = z := by apply Complex.ext <;> simp [γ]
  have hγ0 : γ 0 = (z.re : ℂ) := by apply Complex.ext <;> simp [γ]
  change ‖complexNewCenter (γ 1) - complexNewCenter (γ 0)‖ ≤ C * |z.im| * ‖(1 : ℝ) - 0‖ at hmean
  rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmean
  exact hmean

private theorem complexNewCenter_re_ge_neg_one {z : ℂ} (hz : AdmissibleStrip z) :
    -(1 : ℝ) ≤ (complexNewCenter z).re := by
  have hdiff := complexNewCenter_vertical_diff hz (C := 30) (fun t ht => by
    have hz' : AdmissibleStrip ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I) := by
      rcases hz with ⟨hx0, hxpi, hy1, hy2, hmid⟩
      have htabs : |t * z.im| ≤ |z.im| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ = |z.im| := one_mul _
      exact ⟨by simpa using hx0, by simpa using hxpi, by simpa using htabs.trans hy1,
        by simpa using htabs.trans hy2,
        fun h1 h2 => by simpa using htabs.trans (hmid (by simpa using h1) (by simpa using h2))⟩
    exact (complexProfile_strip_core hz').2.2.1)
  have hre_diff : |(complexNewCenter z).re - (complexNewCenter (z.re : ℂ)).re| ≤ 30 * |z.im| := by
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm _).trans hdiff
  have hreal_nn : -(1 / 2 : ℝ) ≤ (complexNewCenter (z.re : ℂ)).re := by
    by_cases hlt : z.re < Real.pi
    · rw [complexNewCenter_real ⟨hz.1, hlt⟩, Complex.ofReal_re]
      have hg := newCenter_goodProfile 0 (by simp [radius])
      linarith [hg.nonneg z.re ⟨hz.1, hlt.le⟩]
    · push_neg at hlt
      have hmean := (convex_Icc (Real.pi - 1 / 100) (Real.pi + 1 / 20)).norm_image_sub_le_of_norm_deriv_le
        (f := fun x : ℝ => complexNewCenter (x : ℂ))
        (fun x hx => by
          have hxS : AdmissibleStrip (x : ℂ) := ⟨by simp; linarith [hx.1, Real.pi_gt_d2], by simpa using hx.2,
            by simp; linarith [hx.1, Real.pi_gt_d2], by simp, fun _ _ => by simp; linarith [hx.1, Real.pi_gt_d2]⟩
          have hd := (complexProfile_strip_core hxS).1.differentiableAt.hasDerivAt
          exact ((hd.hasFDerivAt.restrictScalars ℝ).comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt.differentiableAt)
        (fun x hx => by
          have hxS : AdmissibleStrip (x : ℂ) := ⟨by simp; linarith [hx.1, Real.pi_gt_d2], by simpa using hx.2,
            by simp; linarith [hx.1, Real.pi_gt_d2], by simp, fun _ _ => by simp; linarith [hx.1, Real.pi_gt_d2]⟩
          have hd := (complexProfile_strip_core hxS).1.differentiableAt.hasDerivAt
          have hcomp : HasDerivAt (fun t : ℝ => complexNewCenter (t : ℂ)) (deriv complexNewCenter (x : ℂ)) x := by
            simpa using ((hd.hasFDerivAt.restrictScalars ℝ).comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt
          rw [hcomp.deriv]
          exact (complexProfile_strip_core hxS).2.2.2.2.2 (by simp; linarith [hx.1, Real.pi_gt_d2]))
        (⟨le_rfl, by linarith⟩ : Real.pi - 1 / 100 ∈ Icc (Real.pi - 1 / 100) (Real.pi + 1 / 20))
        ⟨by linarith, hz.2.1⟩
      have h31_oo : Real.pi - 1 / 100 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_gt_d2], by linarith⟩
      dsimp only at hmean
      rw [complexNewCenter_real h31_oo, Real.norm_eq_abs] at hmean
      have hdist : |z.re - (Real.pi - 1 / 100)| ≤ 6 / 100 := by
        rw [abs_of_nonneg (by linarith)]; linarith [hz.2.1]
      have hre2 : |(complexNewCenter (z.re : ℂ) - (initialNewtonProfile (Real.pi - 1 / 100) : ℂ)).re| ≤
          7 * (6 / 100) :=
        (Complex.abs_re_le_norm _).trans (hmean.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))
      simp only [Complex.sub_re, Complex.ofReal_re] at hre2
      have hg := newCenter_goodProfile 0 (by simp [radius])
      have hnn := hg.nonneg (Real.pi - 1 / 100) ⟨h31_oo.1, h31_oo.2.le⟩
      linarith [(abs_le.mp hre2).1]
  have hy60 : 30 * |z.im| ≤ 1 / 2 := by linarith [hz.2.2.2.1]
  linarith [(abs_le.mp hre_diff).1]

/-! ### Part 5: Complex Reflected & Full Trace and General `cosh u - cos v` Lower Bound -/

noncomputable def complexRefD (d t : ℝ) (z : ℂ) : ℂ :=
  Complex.cosh ((t : ℂ) - complexNewCenter z) - Complex.cos (z + (d : ℂ))

noncomputable def complexRefTrace (d t p : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-complexNewCenter z) * (deriv complexNewCenter z + (p : ℂ)) *
    (Complex.log (complexRefD d t z) - Complex.log (complexRegN z) - (t : ℂ))

noncomputable def complexFullTrace (d t p : ℝ) (z : ℂ) : ℂ :=
  complexRegTrace d t p z + complexRefTrace d t p z

private theorem complexRefD_real {d t s : ℝ} (hs : s ∈ Ioo (0 : ℝ) Real.pi) :
    complexRefD d t (s : ℂ) = (kernelDplus d t s (initialNewtonProfile s) : ℂ) := by
  unfold complexRefD kernelDplus
  rw [complexNewCenter_real hs]; push_cast; rfl

private theorem complexRefTrace_real {d t p s : ℝ} (hs : s ∈ Ioo (0 : ℝ) Real.pi)
    (hN : 0 ≤ kernelN s (initialNewtonProfile s))
    (hDp : 0 ≤ kernelDplus d t s (initialNewtonProfile s)) :
    (complexRefTrace d t p (s : ℂ)).re = realReflectedTrace d t p s := by
  unfold complexRefTrace realReflectedTrace
  rw [complexNewCenter_real hs, complexNewCenter_deriv_real hs, complexRegN_real hs, complexRefD_real hs,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_add,
    ← Complex.ofReal_log hDp, ← Complex.ofReal_log hN, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem complexRefTrace_analyticAt {z : ℂ} {d t p : ℝ}
    (hG : AnalyticAt ℂ complexNewCenter z)
    (hN : complexRegN z ∈ Complex.slitPlane)
    (hDp : complexRefD d t z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (complexRefTrace d t p) z := by
  have hc (x : ℂ) : AnalyticAt ℂ Complex.cos x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cos
  have hh (x : ℂ) : AnalyticAt ℂ Complex.cosh x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cosh
  have ha : AnalyticAt ℂ complexRegN z := ((hh _).comp hG).sub (hc z)
  have hb : AnalyticAt ℂ (complexRefD d t) z :=
    ((hh _).comp (f := fun s => (t : ℂ) - complexNewCenter s) (analyticAt_const.sub hG)).sub
      ((hc _).comp (f := fun s => s + (d : ℂ)) (analyticAt_id.add analyticAt_const))
  unfold complexRefTrace
  exact (((analyticAt_cexp (z := -complexNewCenter z)).comp (f := fun s => -complexNewCenter s) hG.neg).mul
    (hG.deriv.add analyticAt_const)).mul (((hb.clog hDp).sub (ha.clog hN)).sub analyticAt_const)

private theorem re_cosh_sub_cos_lower {u v : ℂ}
    (hv_pi : |v.re| ≤ Real.pi) (hv_im : |v.im| ≤ 1 / 60) (hu_im : |u.im| ≤ 1)
    (hdom : v.im ^ 2 + u.im ^ 2 / 2 ≤ (1 / 6) * v.re ^ 2) :
    min ((1 / 30 : ℝ) * v.re ^ 2) (1 / 2) ≤ (Complex.cosh u - Complex.cos v).re := by
  have hcoef : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcos_v : Real.cos v.re ≤ 1 - (1 / 5) * v.re ^ 2 := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq hv_pi
    nlinarith [sq_nonneg v.re]
  have hcosh_v : Real.cosh v.im ≤ 1 + v.im ^ 2 := by
    have h3 := Real.exp_bound (x := v.im) (by linarith : |v.im| ≤ 1) (n := 3) (by decide)
    have h4 := Real.exp_bound (x := -v.im) (by simpa using (by linarith : |v.im| ≤ 1)) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat,
      Nat.succ_eq_add_one, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, abs_neg] at h3 h4
    have h3' : Real.exp v.im ≤ 1 + v.im + v.im ^ 2 / 2 + |v.im| ^ 3 * (4 / 18) := by
      have := (abs_le.mp h3).2; linarith
    have h4' : Real.exp (-v.im) ≤ 1 + -v.im + (-v.im) ^ 2 / 2 + |v.im| ^ 3 * (4 / 18) := by
      have := (abs_le.mp h4).2; linarith
    have habs3 : |v.im| ^ 3 ≤ v.im ^ 2 / 60 := by
      have : |v.im| ^ 3 = |v.im| ^ 2 * |v.im| := by ring
      rw [this, sq_abs]; nlinarith only [hv_im, sq_nonneg v.im]
    rw [Real.cosh_eq]
    have hnsq : (-v.im) ^ 2 = v.im ^ 2 := neg_sq v.im
    rw [hnsq] at h4'
    linarith only [h3', h4', habs3, sq_nonneg v.im]
  have hcos_u : 1 - u.im ^ 2 / 2 ≤ Real.cos u.im := Real.one_sub_sq_div_two_le_cos
  have hu2 : u.im ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu_im]
  have hC : 1 - u.im ^ 2 / 2 ≤ Real.cosh u.re * Real.cos u.im := by
    calc 1 - u.im ^ 2 / 2 = 1 * (1 - u.im ^ 2 / 2) := (one_mul _).symm
      _ ≤ Real.cosh u.re * Real.cos u.im :=
        mul_le_mul (Real.one_le_cosh u.re) hcos_u (by linarith) (by linarith [Real.one_le_cosh u.re])
  simp only [Complex.sub_re, complex_cosh_re_formula, complex_cos_re_formula]
  by_cases hcn : 0 ≤ Real.cos v.re
  · have hD : Real.cos v.re * Real.cosh v.im ≤ (1 - (1 / 5) * v.re ^ 2) * (1 + v.im ^ 2) :=
      mul_le_mul hcos_v hcosh_v (by linarith [Real.one_le_cosh v.im]) (by linarith)
    exact le_trans (min_le_left _ _) (by nlinarith [sq_nonneg v.re, sq_nonneg v.im])
  · push_neg at hcn
    have hD : Real.cos v.re * Real.cosh v.im ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcn.le (by linarith [Real.one_le_cosh v.im])
    exact le_trans (min_le_right _ _) (by linarith)

private theorem complex_log_cosh_sub_cos_cap {u v : ℂ}
    (hu : ‖u‖ ≤ 40) (hv : ‖v‖ ≤ 8)
    (hRe : (2 : ℝ) ^ (-120 : ℤ) ≤ (Complex.cosh u - Complex.cos v).re) :
    ‖Complex.log (Complex.cosh u - Complex.cos v)‖ ≤ 130 := by
  let w := Complex.cosh u - Complex.cos v
  have hlo : (2 : ℝ) ^ (-120 : ℤ) ≤ ‖w‖ :=
    hRe.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hlo
  have hsum : ‖w‖ ≤ Real.exp 40 + Real.exp 8 :=
    (norm_sub_le _ _).trans (add_le_add
      ((complex_cosh_norm_cap u).trans (Real.exp_le_exp.mpr hu))
      ((complex_cos_norm_cap v).trans (Real.exp_le_exp.mpr hv)))
  have hhi : ‖w‖ ≤ Real.exp 42 := by
    have he : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h8 : Real.exp 8 ≤ Real.exp 40 := Real.exp_le_exp.mpr (by norm_num)
    have h42 : Real.exp 42 = Real.exp 40 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 40]
  have hlower : -120 ≤ Real.log ‖w‖ := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-120 : ℤ)) hlo
    rw [Real.log_zpow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast at h1; linarith
  have hupper : Real.log ‖w‖ ≤ 42 := by
    have h1 := Real.log_le_log hpos hhi; rwa [Real.log_exp] at h1
  have habs : |Real.log ‖w‖| ≤ 120 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi w, Real.pi_lt_d2]

private theorem panelJoukowski_re_im_bounds {m h : ℝ} (hh : 0 ≤ h) {w : ℂ} (hw : w ∈ unitAnnulus) :
    |(panelJoukowski m h w).re - m| ≤ 5 * h / 4 ∧
    |(panelJoukowski m h w).im| ≤ 3 * h / 4 := by
  have hw1 : (1 / 2 : ℝ) ≤ ‖w‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hw.2
  have hw2 : ‖w‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hpos : 0 < ‖w‖ := by linarith
  have hre : (w + w⁻¹).re = w.re * (1 + (‖w‖ ^ 2)⁻¹) := by
    rw [Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq]; ring
  have him : (w + w⁻¹).im = w.im * (1 - (‖w‖ ^ 2)⁻¹) := by
    rw [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
  have hre_abs : |(w + w⁻¹).re| ≤ 5 / 2 := by
    rw [hre, abs_mul]
    have hwre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h1 : 0 ≤ 1 + (‖w‖ ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg h1]
    have hmul := mul_le_mul_of_nonneg_right hwre h1
    have heq : ‖w‖ * (1 + (‖w‖ ^ 2)⁻¹) = ‖w‖ + ‖w‖⁻¹ := by field_simp [hpos.ne']; ring
    rw [heq] at hmul
    have hbound : ‖w‖ + ‖w‖⁻¹ ≤ 5 / 2 := by
      have hprod : 0 ≤ (2 - ‖w‖) * (2 * ‖w‖ - 1) := mul_nonneg (by linarith) (by linarith)
      have hdiff : 5 / 2 - (‖w‖ + ‖w‖⁻¹) = (2 - ‖w‖) * (2 * ‖w‖ - 1) / (2 * ‖w‖) := by
        field_simp [hpos.ne']; ring
      have : 0 ≤ (2 - ‖w‖) * (2 * ‖w‖ - 1) / (2 * ‖w‖) := div_nonneg hprod (by positivity)
      linarith
    exact hmul.trans hbound
  have him_abs : |(w + w⁻¹).im| ≤ 3 / 2 := by
    rw [him, abs_mul]
    have hwim : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hmul := mul_le_mul_of_nonneg_right hwim (abs_nonneg (1 - (‖w‖ ^ 2)⁻¹))
    have hbound : ‖w‖ * |1 - (‖w‖ ^ 2)⁻¹| ≤ 3 / 2 := by
      have heq : ‖w‖ * (1 - (‖w‖ ^ 2)⁻¹) = ‖w‖ - ‖w‖⁻¹ := by field_simp [hpos.ne']; ring
      have habs : ‖w‖ * |1 - (‖w‖ ^ 2)⁻¹| = |‖w‖ * (1 - (‖w‖ ^ 2)⁻¹)| := by
        rw [abs_mul, abs_of_pos hpos]
      rw [habs, heq, abs_le]
      have hinv_hi : ‖w‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by linarith)
      have hinv_lo : (1 / 2 : ℝ) ≤ ‖w‖⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).2 (by linarith)
      constructor <;> linarith
    exact hmul.trans hbound
  unfold panelJoukowski
  constructor
  · have hsub : ((m : ℂ) + (h : ℂ) * (w + w⁻¹) / 2).re - m = h * (w + w⁻¹).re / 2 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsub, abs_div, abs_mul, abs_of_nonneg hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hre_abs hh
    linarith
  · have him' : ((m : ℂ) + (h : ℂ) * (w + w⁻¹) / 2).im = h * (w + w⁻¹).im / 2 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [him', abs_div, abs_mul, abs_of_nonneg hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left him_abs hh
    linarith

/-- Admissible graded cell condition for `realFullTrace` Gauss-32 error on `[m - h, m + h]`. -/
def AdmissibleFullCell (d m h : ℝ) : Prop :=
  0 < h ∧
  (2 : ℝ) ^ (-50 : ℤ) ≤ m - h ∧
  m + h ≤ Real.pi ∧
  h ≤ 1 / 140 ∧
  6 * h ≤ m ∧
  12 * h ≤ |m - d| ∧
  (2 : ℝ) ^ (-40 : ℤ) ≤ |m - d| ∧
  (m - 5 * h / 4 ≤ 1 / 2 → 1 / 100 < m + 5 * h / 4 → 16 * h ≤ m) ∧
  (1 / 2 < m + 5 * h / 4 → m - 5 * h / 4 < 5 / 2 → (5 * h / 4 + 3 / 10 ≤ |m - d| ∨ 45 * h ≤ |m - d|)) ∧
  (5 / 2 ≤ m + 5 * h / 4 → h ≤ 1 / 200)

private theorem admissibleStrip_vertical_seg {z : ℂ} (hz : AdmissibleStrip z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AdmissibleStrip ((z.re : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) := by
  rcases hz with ⟨hx0, hxpi, hy1, hy2, hmid⟩
  have htabs : |s * z.im| ≤ |z.im| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    calc s * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ = |z.im| := one_mul _
  exact ⟨by simpa using hx0, by simpa using hxpi, by simpa using htabs.trans hy1,
    by simpa using htabs.trans hy2,
    fun h1 h2 => by simpa using htabs.trans (hmid (by simpa using h1) (by simpa using h2))⟩

private theorem complexNewCenter_im_le_of_C {z : ℂ} (hz : AdmissibleStrip z) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv complexNewCenter ((z.re : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ C) :
    |(complexNewCenter z).im| ≤ C * |z.im| := by
  have hv := complexNewCenter_vertical_diff hz hC
  have hreal_im : (complexNewCenter (z.re : ℂ)).im = 0 := by
    by_cases hlt : z.re < Real.pi
    · rw [complexNewCenter_real ⟨hz.1, hlt⟩, Complex.ofReal_im]
    · have hArg_r : (complexCenterArg (z.re : ℂ)).im = 0 := by
        rw [(complexCenterArg_re_im _).2, (complexCenterA_re_im _).2]; simp
      have hArg_pos : 0 < (complexCenterArg (z.re : ℂ)).re := by
        have hz0 : AdmissibleStrip (z.re : ℂ) :=
          ⟨by simpa using hz.1, by simpa using hz.2.1, by simp; linarith [hz.1],
           by simp, fun _ _ => by simp; linarith [hz.1]⟩
        exact (complexArg_basic hz0).1
      have hLog_im : (Complex.log (complexCenterArg (z.re : ℂ))).im = 0 := by
        rw [Complex.log_im, Complex.arg_of_re_nonneg hArg_pos.le, hArg_r, zero_div, Real.arcsin_zero]
      have hZ_im : (complexCenterZ (z.re : ℂ)).im = 0 := by
        unfold complexCenterZ; rw [Complex.inv_im, Complex.sub_im, Complex.one_im, hLog_im]; simp
      have hZ_eq : complexCenterZ (z.re : ℂ) = ((complexCenterZ (z.re : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [hZ_im]
      unfold complexNewCenter
      rw [hZ_eq, complexCenterPolynomial_real, complexCenterA_real]
      simp
  have him_eq : (complexNewCenter z).im = (complexNewCenter z - complexNewCenter (z.re : ℂ)).im := by
    simp [hreal_im]
  rw [him_eq]; exact (Complex.abs_im_le_norm _).trans hv

private theorem complexNewCenter_im_bounds {z : ℂ} (hz : AdmissibleStrip z) :
    |(complexNewCenter z).im| ≤ 30 * |z.im| ∧
    (z.re ≤ 1 / 100 → |(complexNewCenter z).im| ≤ 3 * |z.im|) ∧
    (z.re ≤ 1 / 2 → |(complexNewCenter z).im| ≤ 7 * |z.im|) ∧
    (5 / 2 ≤ z.re → |(complexNewCenter z).im| ≤ 7 * |z.im|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact complexNewCenter_im_le_of_C hz (fun s hs =>
      (complexProfile_strip_core (admissibleStrip_vertical_seg hz hs)).2.2.1)
  · intro h1
    exact complexNewCenter_im_le_of_C hz (fun s hs =>
      (complexProfile_strip_core (admissibleStrip_vertical_seg hz hs)).2.2.2.1 (by simpa using h1))
  · intro h2
    exact complexNewCenter_im_le_of_C hz (fun s hs =>
      (complexProfile_strip_core (admissibleStrip_vertical_seg hz hs)).2.2.2.2.1 (by simpa using h2))
  · intro h52
    exact complexNewCenter_im_le_of_C hz (fun s hs =>
      (complexProfile_strip_core (admissibleStrip_vertical_seg hz hs)).2.2.2.2.2 (by simpa using h52))

set_option maxHeartbeats 400000 in
private theorem admissibleFullCell_point_bounds {d m h : ℝ}
    (hd : d ∈ Icc (5 / 2 : ℝ) 3) (hcell : AdmissibleFullCell d m h)
    {w : ℂ} (hw : w ∈ unitAnnulus) :
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let z := panelJoukowski m h w
    AnalyticAt ℂ (complexFullTrace d t p) z ∧
    ‖complexFullTrace d t p z‖ ≤ 200000 := by
  intro t p z
  rcases hcell with ⟨hh, hlo50, hhipi, hh140, h6m, h12d, hmd40, hmid_small, hmid_big, hhi200⟩
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  obtain ⟨hre_d, him_d⟩ := panelJoukowski_re_im_bounds (m := m) hh.le hw
  change |z.re - m| ≤ 5 * h / 4 at hre_d
  change |z.im| ≤ 3 * h / 4 at him_d
  have hre_lo : m - 5 * h / 4 ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hre_hi : z.re ≤ m + 5 * h / 4 := by linarith [(abs_le.mp hre_d).2]
  have hz_re_pos : (2 : ℝ) ^ (-52 : ℤ) ≤ z.re := by
    calc (2 : ℝ) ^ (-52 : ℤ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-50 : ℤ) := by norm_num
      _ ≤ (1 / 2 : ℝ) * (m - h) := mul_le_mul_of_nonneg_left hlo50 (by norm_num)
      _ ≤ m - 5 * h / 4 := by linarith [h6m, hh]
      _ ≤ z.re := hre_lo
  have hz_re_hi50 : z.re ≤ Real.pi + 1 / 50 := by linarith
  have hz_re_hi : z.re ≤ Real.pi + 1 / 20 := by linarith
  have hz_im_180 : |z.im| ≤ 3 / 560 := by linarith
  have hz_im_60 : |z.im| ≤ 1 / 60 := by linarith
  have hz_im_6 : |z.im| ≤ z.re / 6 := by linarith
  have hz_strip : AdmissibleStrip z := by
    refine ⟨lt_of_lt_of_le (by positivity) hz_re_pos, hz_re_hi, hz_im_6, hz_im_60, ?_⟩
    intro h1 h2
    have h16 := hmid_small (by linarith) (by linarith)
    linarith
  obtain ⟨hG_anal, hG_norm, hGd_30, _, _, _⟩ := complexProfile_strip_core hz_strip
  have hG_re_lo := complexNewCenter_re_ge_neg_one hz_strip
  obtain ⟨hg_im_30, hg_im_3, hg_im_7, hg_im_7r⟩ := complexNewCenter_im_bounds hz_strip
  have hg_im_1 : |(complexNewCenter z).im| ≤ 1 := by linarith
  -- 1. `Re(complexRegN z) ≥ 2^(-120)`
  have hN_re : (2 : ℝ) ^ (-120 : ℤ) ≤ (complexRegN z).re := by
    by_cases hlt : z.re ≤ Real.pi
    · have hdom : z.im ^ 2 + (complexNewCenter z).im ^ 2 / 2 ≤ (1 / 6) * z.re ^ 2 := by
        by_cases h1 : z.re ≤ 1 / 100
        · have hg3 := hg_im_3 h1
          have hsq1 : (complexNewCenter z).im ^ 2 ≤ 9 * z.im ^ 2 := by
            have := abs_le.mp hg3; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
          have hsq2 : z.im ^ 2 ≤ z.re ^ 2 / 36 := by
            have := abs_le.mp hz_im_6; nlinarith only [this.1, this.2, sq_abs z.im]
          linarith [hsq1, hsq2, sq_nonneg z.re]
        · push_neg at h1
          by_cases h2 : z.re ≤ 1 / 2
          · have hg7 := hg_im_7 h2
            have h16 := hmid_small (by linarith) (by linarith)
            have hz16 : |z.im| ≤ z.re / 16 := by linarith
            have hsq1 : (complexNewCenter z).im ^ 2 ≤ 49 * z.im ^ 2 := by
              have := abs_le.mp hg7; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
            have hsq2 : z.im ^ 2 ≤ z.re ^ 2 / 256 := by
              have := abs_le.mp hz16; nlinarith only [this.1, this.2, sq_abs z.im]
            linarith [hsq1, hsq2, sq_nonneg z.re]
          · push_neg at h2
            have hsq1 : (complexNewCenter z).im ^ 2 ≤ 900 * z.im ^ 2 := by
              have := abs_le.mp hg_im_30; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
            have hsq2 : z.im ^ 2 ≤ (3 / 560 : ℝ) ^ 2 := by
              have := abs_le.mp hz_im_180; nlinarith only [this.1, this.2]
            have hsq3 : (1 / 4 : ℝ) ≤ z.re ^ 2 := by nlinarith only [h2]
            linarith only [hsq1, hsq2, hsq3]
      have hmin := re_cosh_sub_cos_lower (u := complexNewCenter z) (v := z)
        (by rw [abs_of_pos hz_strip.1]; exact hlt) hz_im_60 hg_im_1 hdom
      have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * z.re ^ 2) (1 / 2) := by
        apply le_min
        · have hz2 : ((2 : ℝ) ^ (-52 : ℤ)) ^ 2 ≤ z.re ^ 2 := by
            nlinarith only [hz_re_pos, show (0 : ℝ) < (2 : ℝ) ^ (-52 : ℤ) by positivity]
          have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * ((2 : ℝ) ^ (-52 : ℤ)) ^ 2 := by norm_num
          exact hnum.trans (mul_le_mul_of_nonneg_left hz2 (by norm_num))
        · norm_num
      exact hlo2.trans hmin
    · push_neg at hlt
      have hcos_neg : Real.cos z.re ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      have hcos_u : 1 - (complexNewCenter z).im ^ 2 / 2 ≤ Real.cos (complexNewCenter z).im :=
        Real.one_sub_sq_div_two_le_cos
      have hu2 : (complexNewCenter z).im ^ 2 ≤ 1 := by
        have := abs_le.mp hg_im_1; nlinarith only [this.1, this.2]
      have hC : 1 / 2 ≤ Real.cosh (complexNewCenter z).re * Real.cos (complexNewCenter z).im := by
        calc (1 / 2 : ℝ) ≤ 1 * (1 - (complexNewCenter z).im ^ 2 / 2) := by linarith
          _ ≤ Real.cosh (complexNewCenter z).re * Real.cos (complexNewCenter z).im :=
            mul_le_mul (Real.one_le_cosh _) hcos_u (by linarith) (by linarith [Real.one_le_cosh (complexNewCenter z).re])
      have hD : Real.cos z.re * Real.cosh z.im ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcos_neg (by linarith [Real.one_le_cosh z.im])
      unfold complexRegN
      simp only [Complex.sub_re, complex_cosh_re_formula, complex_cos_re_formula]
      calc (2 : ℝ) ^ (-120 : ℤ) ≤ 1 / 2 := by norm_num
        _ ≤ Real.cosh (complexNewCenter z).re * Real.cos (complexNewCenter z).im -
              Real.cos z.re * Real.cosh z.im := by linarith [hC, hD]
  -- 2. `Re(complexRegD d t z) ≥ 2^(-120)`
  have hDm_re : (2 : ℝ) ^ (-120 : ℤ) ≤ (complexRegD d t z).re := by
    have hzd_re : (z - (d : ℂ)).re = z.re - d := by simp
    have hzd_im : (z - (d : ℂ)).im = z.im := by simp
    have htg_im : ((t : ℂ) - complexNewCenter z).im = -(complexNewCenter z).im := by simp
    have hzd_pi : |(z - (d : ℂ)).re| ≤ Real.pi := by
      rw [hzd_re, abs_le]; constructor <;> linarith [hd.1, hd.2]
    have hzd_lo : (43 / 48 : ℝ) * |m - d| ≤ |z.re - d| := by
      have h1 : |(z.re - d) - (m - d)| ≤ 5 * h / 4 := by
        simpa [show z.re - d - (m - d) = z.re - m by ring] using hre_d
      have h2 := abs_sub_abs_le_abs_sub (m - d) (z.re - d)
      rw [abs_sub_comm (m - d) (z.re - d)] at h2
      linarith only [h1, h2, h12d]
    have hzd_pos_lb : (2 : ℝ) ^ (-52 : ℤ) ≤ |z.re - d| := by
      calc (2 : ℝ) ^ (-52 : ℤ) ≤ (43 / 48 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by norm_num
        _ ≤ (43 / 48 : ℝ) * |m - d| := mul_le_mul_of_nonneg_left hmd40 (by norm_num)
        _ ≤ |z.re - d| := hzd_lo
    have hdom_Dm : (z - (d : ℂ)).im ^ 2 + ((t : ℂ) - complexNewCenter z).im ^ 2 / 2 ≤
        (1 / 6) * (z - (d : ℂ)).re ^ 2 := by
      rw [hzd_im, htg_im, neg_sq, hzd_re]
      by_cases h52 : 5 / 2 ≤ z.re
      · have hg7 := hg_im_7r h52
        have hsq1 : (complexNewCenter z).im ^ 2 ≤ 49 * z.im ^ 2 := by
          have := abs_le.mp hg7; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
        have hrat : |z.im| ≤ (3 / 43) * |z.re - d| := by
          have h2 : 3 * h / 4 ≤ (3 / 48) * |m - d| := by linarith only [h12d]
          linarith only [him_d, h2, hzd_lo]
        have hsq2 : z.im ^ 2 ≤ (3 / 43 : ℝ) ^ 2 * (z.re - d) ^ 2 := by
          have := abs_le.mp hrat; nlinarith only [this.1, this.2, sq_abs (z.re - d), sq_abs z.im]
        nlinarith only [hsq1, hsq2, sq_nonneg (z.re - d)]
      · push_neg at h52
        have hsq1 : (complexNewCenter z).im ^ 2 ≤ 900 * z.im ^ 2 := by
          have := abs_le.mp hg_im_30; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
        have hsq2 : z.im ^ 2 ≤ (3 / 560 : ℝ) ^ 2 := by
          have := abs_le.mp hz_im_180; nlinarith only [this.1, this.2]
        by_cases hhalf : z.re ≤ 1 / 2
        · have hbig : (3 / 10 : ℝ) ≤ |z.re - d| := by
            rw [abs_of_neg (by linarith [hd.1])]; linarith [hd.1]
          have hsq3 : (3 / 10 : ℝ) ^ 2 ≤ (z.re - d) ^ 2 := by nlinarith only [hbig, sq_abs (z.re - d)]
          linarith only [hsq1, hsq2, hsq3]
        · push_neg at hhalf
          rcases hmid_big (by linarith) (by linarith) with hmb | h45
          · have hbig : (3 / 10 : ℝ) ≤ |z.re - d| := by
              have h1 : |(z.re - d) - (m - d)| ≤ 5 * h / 4 := by
                simpa [show z.re - d - (m - d) = z.re - m by ring] using hre_d
              have h2 := abs_sub_abs_le_abs_sub (m - d) (z.re - d)
              rw [abs_sub_comm (m - d) (z.re - d)] at h2
              linarith
            have hsq3 : (3 / 10 : ℝ) ^ 2 ≤ (z.re - d) ^ 2 := by nlinarith only [hbig, sq_abs (z.re - d)]
            linarith only [hsq1, hsq2, hsq3]
          · have hrat : |z.im| ≤ (3 / 175) * |z.re - d| := by
              have h1 : |(z.re - d) - (m - d)| ≤ 5 * h / 4 := by
                simpa [show z.re - d - (m - d) = z.re - m by ring] using hre_d
              have h2 := abs_sub_abs_le_abs_sub (m - d) (z.re - d)
              rw [abs_sub_comm (m - d) (z.re - d)] at h2
              have h35 : (35 / 36 : ℝ) * |m - d| ≤ |z.re - d| := by linarith only [h1, h2, h45]
              have h60 : 3 * h / 4 ≤ (1 / 60 : ℝ) * |m - d| := by linarith only [h45]
              linarith only [him_d, h60, h35]
            have hsq2' : z.im ^ 2 ≤ (3 / 175 : ℝ) ^ 2 * (z.re - d) ^ 2 := by
              have := abs_le.mp hrat; nlinarith only [this.1, this.2, sq_abs (z.re - d), sq_abs z.im]
            linarith [hsq1, hsq2', sq_nonneg (z.re - d)]
    have hmin := re_cosh_sub_cos_lower (u := (t : ℂ) - complexNewCenter z) (v := z - (d : ℂ))
      hzd_pi (by rw [hzd_im]; exact hz_im_60) (by rw [htg_im, abs_neg]; exact hg_im_1) hdom_Dm
    have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * (z - (d : ℂ)).re ^ 2) (1 / 2) := by
      apply le_min
      · rw [hzd_re]
        have hz2 : ((2 : ℝ) ^ (-52 : ℤ)) ^ 2 ≤ (z.re - d) ^ 2 := by
          nlinarith only [hzd_pos_lb, sq_abs (z.re - d), show (0 : ℝ) < (2 : ℝ) ^ (-52 : ℤ) by positivity]
        have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * ((2 : ℝ) ^ (-52 : ℤ)) ^ 2 := by norm_num
        exact hnum.trans (mul_le_mul_of_nonneg_left hz2 (by norm_num))
      · norm_num
    exact hlo2.trans hmin
  -- 3. `Re(complexRefD d t z) ≥ 2^(-120)`
  have hDp_re : (2 : ℝ) ^ (-120 : ℤ) ≤ (complexRefD d t z).re := by
    have htg_im : ((t : ℂ) - complexNewCenter z).im = -(complexNewCenter z).im := by simp
    by_cases hpi_le : z.re + d ≤ Real.pi
    · have hv_pi : |(z + (d : ℂ)).re| ≤ Real.pi := by
        simp only [Complex.add_re, Complex.ofReal_re]
        rw [abs_of_pos (by linarith [hd.1, hz_strip.1])]; exact hpi_le
      have hv_re_ge : (5 / 2 : ℝ) ≤ (z + (d : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [hd.1, hz_strip.1]
      have hdom_Dp : (z + (d : ℂ)).im ^ 2 + ((t : ℂ) - complexNewCenter z).im ^ 2 / 2 ≤
          (1 / 6) * (z + (d : ℂ)).re ^ 2 := by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero, htg_im, neg_sq]
        have hsq1 : (complexNewCenter z).im ^ 2 ≤ 900 * z.im ^ 2 := by
          have := abs_le.mp hg_im_30; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
        have hsq2 : z.im ^ 2 ≤ (3 / 560 : ℝ) ^ 2 := by
          have := abs_le.mp hz_im_180; nlinarith only [this.1, this.2]
        have hsq3 : (25 / 4 : ℝ) ≤ (z + (d : ℂ)).re ^ 2 := by nlinarith only [hv_re_ge]
        linarith only [hsq1, hsq2, hsq3]
      have hmin := re_cosh_sub_cos_lower (u := (t : ℂ) - complexNewCenter z) (v := z + (d : ℂ))
        hv_pi (by simpa using hz_im_60) (by rw [htg_im, abs_neg]; exact hg_im_1) hdom_Dp
      have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * (z + (d : ℂ)).re ^ 2) (1 / 2) := by
        apply le_min
        · have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * (25 / 4 : ℝ) := by norm_num
          have hsq3 : (25 / 4 : ℝ) ≤ (z + (d : ℂ)).re ^ 2 := by nlinarith only [hv_re_ge]
          exact hnum.trans (mul_le_mul_of_nonneg_left hsq3 (by norm_num))
        · norm_num
      exact hlo2.trans hmin
    · push_neg at hpi_le
      have hcos_eq : Complex.cos (z + (d : ℂ)) = Complex.cos (z + (d : ℂ) - (2 * Real.pi : ℂ)) := by
        have : z + (d : ℂ) = (z + (d : ℂ) - (2 * Real.pi : ℂ)) + 2 * (Real.pi : ℂ) := by ring
        conv_lhs => rw [this]
        exact Complex.cos_add_two_pi _
      unfold complexRefD; rw [hcos_eq]
      set v := z + (d : ℂ) - (2 * Real.pi : ℂ)
      have hv_re : v.re = z.re + d - 2 * Real.pi := by simp [v]
      have hv_im : v.im = z.im := by simp [v]
      have hv_neg : v.re ≤ -(1 / 10 : ℝ) := by rw [hv_re]; linarith [hd.2, hz_re_hi50]
      have hv_pi : |v.re| ≤ Real.pi := by rw [abs_of_neg (by linarith), hv_re]; linarith
      have hdom_Dp : v.im ^ 2 + ((t : ℂ) - complexNewCenter z).im ^ 2 / 2 ≤ (1 / 6) * v.re ^ 2 := by
        rw [hv_im, htg_im, neg_sq]
        by_cases h52 : 5 / 2 ≤ z.re
        · have hh200 := hhi200 (by linarith)
          have hzim200 : |z.im| ≤ 3 / 800 := by linarith
          have hg7 := hg_im_7r h52
          have hsq1 : (complexNewCenter z).im ^ 2 ≤ 49 * z.im ^ 2 := by
            have := abs_le.mp hg7; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
          have hsq2 : z.im ^ 2 ≤ (3 / 800 : ℝ) ^ 2 := by
            have := abs_le.mp hzim200; nlinarith only [this.1, this.2]
          have hsq3 : (1 / 100 : ℝ) ≤ v.re ^ 2 := by nlinarith only [hv_neg]
          linarith only [hsq1, hsq2, hsq3]
        · push_neg at h52
          have hv_big : v.re ≤ -(7 / 10 : ℝ) := by rw [hv_re]; linarith [hd.2]
          have hsq1 : (complexNewCenter z).im ^ 2 ≤ 900 * z.im ^ 2 := by
            have := abs_le.mp hg_im_30; nlinarith only [this.1, this.2, abs_nonneg z.im, sq_abs z.im]
          have hsq2 : z.im ^ 2 ≤ (3 / 560 : ℝ) ^ 2 := by
            have := abs_le.mp hz_im_180; nlinarith only [this.1, this.2]
          have hsq3 : (49 / 100 : ℝ) ≤ v.re ^ 2 := by nlinarith only [hv_big]
          linarith only [hsq1, hsq2, hsq3]
      have hmin := re_cosh_sub_cos_lower (u := (t : ℂ) - complexNewCenter z) (v := v)
        hv_pi (by rw [hv_im]; exact hz_im_60) (by rw [htg_im, abs_neg]; exact hg_im_1) hdom_Dp
      have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * v.re ^ 2) (1 / 2) := by
        apply le_min
        · have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * (1 / 100 : ℝ) := by norm_num
          have hsq3 : (1 / 100 : ℝ) ≤ v.re ^ 2 := by nlinarith only [hv_neg]
          exact hnum.trans (mul_le_mul_of_nonneg_left hsq3 (by norm_num))
        · norm_num
      exact hlo2.trans hmin
  have hd_oo : d ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have ht_rng : 0 ≤ t ∧ t ≤ 16 := by
    have hg := newCenter_goodProfile 0 (by simp [radius])
    exact ⟨hg.nonneg d ⟨hd_oo.1, hd_oo.2.le⟩, by linarith [hg.cap d ⟨hd_oo.1, hd_oo.2.le⟩]⟩
  have hp_bd : |p| ≤ 22 := initial_real_slope_bound hd_oo
  have hN_slit : complexRegN z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hN_re))
  have hDm_slit : complexRegD d t z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hDm_re))
  have hDp_slit : complexRefD d t z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hDp_re))
  constructor
  · exact (complexRegTrace_analyticAt hG_anal hN_slit hDm_slit).add
      (complexRefTrace_analyticAt hG_anal hN_slit hDp_slit)
  · have hz_norm : ‖z‖ ≤ 4 := by
      have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : z.re ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by nlinarith only [hz_strip.1, hz_re_hi, hpi_lt]
      have h3 : z.im ^ 2 ≤ 1 := by have := abs_le.mp hz_im_60; nlinarith only [this.1, this.2]
      nlinarith only [h1, h2, h3, norm_nonneg z]
    have ht_norm : ‖(t : ℂ)‖ ≤ 16 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_rng.1]; exact ht_rng.2
    have hp_norm : ‖(p : ℂ)‖ ≤ 22 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hp_bd
    have hd_norm : ‖(d : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hd.1])]; exact hd.2
    have hN_log : ‖Complex.log (complexRegN z)‖ ≤ 130 :=
      complex_log_cosh_sub_cos_cap (by linarith) (by linarith) hN_re
    have hDm_log : ‖Complex.log (complexRegD d t z)‖ ≤ 130 :=
      complex_log_cosh_sub_cos_cap ((norm_sub_le _ _).trans (by linarith))
        ((norm_sub_le _ _).trans (by linarith)) hDm_re
    have hDp_log : ‖Complex.log (complexRefD d t z)‖ ≤ 130 :=
      complex_log_cosh_sub_cos_cap ((norm_sub_le _ _).trans (by linarith))
        ((norm_add_le _ _).trans (by linarith)) hDp_re
    have hexp : ‖Complex.exp (-complexNewCenter z)‖ ≤ 3 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact (Real.exp_le_exp.mpr (by linarith [hG_re_lo])).trans exp_one_le_three
    have hreg_bd : ‖complexRegTrace d t p z‖ ≤ 100000 := by
      unfold complexRegTrace; rw [norm_mul, norm_mul]
      have h1 : ‖deriv complexNewCenter z - (p : ℂ)‖ ≤ 52 := (norm_sub_le _ _).trans (by linarith)
      have h2 : ‖(t : ℂ) + Complex.log (complexRegN z) - Complex.log (complexRegD d t z)‖ ≤ 276 :=
        (norm_sub_le _ _).trans (by linarith [norm_add_le (t : ℂ) (Complex.log (complexRegN z))])
      exact (mul_le_mul (mul_le_mul hexp h1 (norm_nonneg _) (by norm_num)) h2
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have href_bd : ‖complexRefTrace d t p z‖ ≤ 100000 := by
      unfold complexRefTrace; rw [norm_mul, norm_mul]
      have h1 : ‖deriv complexNewCenter z + (p : ℂ)‖ ≤ 52 := (norm_add_le _ _).trans (by linarith)
      have h2 : ‖Complex.log (complexRefD d t z) - Complex.log (complexRegN z) - (t : ℂ)‖ ≤ 276 :=
        (norm_sub_le _ _).trans (by linarith [norm_sub_le (Complex.log (complexRefD d t z)) (Complex.log (complexRegN z))])
      exact (mul_le_mul (mul_le_mul hexp h1 (norm_nonneg _) (by norm_num)) h2
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    unfold complexFullTrace
    exact (norm_add_le _ _).trans (by linarith)

/-- General Gauss-32 analytic error theorem for `realFullTrace` on any admissible cell `[m - h, m + h]`. -/
theorem realFullTrace_gauss32_error_cell {d m h : ℝ}
    (hd : d ∈ Icc (5 / 2 : ℝ) 3) (hcell : AdmissibleFullCell d m h) :
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    |(∫ s in m - h..m + h, realFullTrace d t p s) -
      (2 * h) * (∑ i : Fin 32, gauss32Weight i *
        realFullTrace d t p (m + h * (2 * gauss32Node i - 1)))| ≤
      (2 * h) * ((8 / 2 ^ 64) * 200000) := by
  intro t p
  have hh : 0 < h := hcell.1
  have hlo50 : (2 : ℝ) ^ (-50 : ℤ) ≤ m - h := hcell.2.1
  have hhipi : m + h ≤ Real.pi := hcell.2.2.1
  let F := fun z : ℂ => complexFullTrace d t p ((m : ℂ) + (h : ℂ) * z)
  have he : joukowskiPull F = complexFullTrace d t p ∘ panelJoukowski m h := by
    funext w; unfold joukowskiPull F panelJoukowski; simp only [Function.comp_apply]; congr 1; ring
  have hA : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus := by
    rw [he]; intro w hw
    have hw0 : w ≠ 0 := by intro h0; exact hw.2 (h0.symm ▸ mem_ball_self (by norm_num))
    exact (admissibleFullCell_point_bounds hd hcell hw).1.comp (panelJoukowski_analyticAt hw0)
  have hM : ∀ w ∈ unitAnnulus, ‖joukowskiPull F w‖ ≤ 200000 := by
    intro w hw; rw [he]; exact (admissibleFullCell_point_bounds hd hcell hw).2
  have hreal_on_oo : ∀ u ∈ Ioo (0 : ℝ) 1,
      (F ((2 * u - 1 : ℝ) : ℂ)).re = realFullTrace d t p (m + h * (2 * u - 1)) := by
    intro u hu
    have hs_pos : 0 < m + h * (2 * u - 1) :=
      lt_of_lt_of_le (by positivity) (hlo50.trans (by nlinarith [hu.1]))
    have hs_lt : m + h * (2 * u - 1) < Real.pi := by nlinarith [hu.2, hhipi]
    have hs_oo : m + h * (2 * u - 1) ∈ Ioo (0 : ℝ) Real.pi := ⟨hs_pos, hs_lt⟩
    have hN : 0 ≤ kernelN (m + h * (2 * u - 1)) (initialNewtonProfile (m + h * (2 * u - 1))) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (m + h * (2 * u - 1)) ^ 2)
        (kernelN_angular_minorant (by rw [abs_of_pos hs_pos]; exact hs_lt.le))
    have hDp : 0 ≤ kernelDplus d t (m + h * (2 * u - 1)) (initialNewtonProfile (m + h * (2 * u - 1))) := by
      unfold kernelDplus
      linarith [Real.cos_le_one (m + h * (2 * u - 1) + d),
        Real.one_le_cosh (t - initialNewtonProfile (m + h * (2 * u - 1)))]
    unfold F complexFullTrace realFullTrace
    have hc : ((m : ℂ) + (h : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) = ((m + h * (2 * u - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.add_re, complexRefTrace_real hs_oo hN hDp]
    rfl
  have hcontF : ContinuousOn (fun u : ℝ => (F ((2 * u - 1 : ℝ) : ℂ)).re) (Icc 0 1) := by
    intro u hu
    let θ := Real.arccos (2 * u - 1)
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := by simp [w, Complex.norm_exp_ofReal_mul_I]
    have hw_mem : w ∈ unitAnnulus :=
      unitAnnulus_mem_of_norm (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num)
    have hpw : panelJoukowski m h w = ((m : ℂ) + (h : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) := by
      unfold panelJoukowski
      have hcos : (w + w⁻¹) / 2 = ((2 * u - 1 : ℝ) : ℂ) := by
        have hw_inv : w⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
          dsimp [w]; rw [← Complex.exp_neg]; congr 1; ring
        rw [hw_inv, show (w + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 = Complex.cos (θ : ℂ) by
          dsimp [w]; rw [Complex.cos, neg_mul]]
        rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [hu.1]) (by linarith [hu.2])]
      rw [mul_div_assoc, hcos]
    have hAn : AnalyticAt ℂ (complexFullTrace d t p) ((m : ℂ) + (h : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) :=
      hpw ▸ (admissibleFullCell_point_bounds hd hcell hw_mem).1
    have hc1 : ContinuousAt (fun s : ℝ => ((m : ℂ) + (h : ℂ) * ((2 * s - 1 : ℝ) : ℂ))) u := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => complexFullTrace d t p ((m : ℂ) + (h : ℂ) * ((2 * s - 1 : ℝ) : ℂ))) u :=
      ContinuousAt.comp (g := complexFullTrace d t p)
        (f := fun s : ℝ => (m : ℂ) + (h : ℂ) * ((2 * s - 1 : ℝ) : ℂ)) hAn.continuousAt hc1
    exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt
  have hi : IntervalIntegrable (fun s : ℝ => (F ((2 * s - 1 : ℝ) : ℂ)).re) volume 0 1 :=
    hcontF.intervalIntegrable_of_Icc zero_le_one
  have hE := gauss32_analytic_error hA hM hi
  have hIntEq : (∫ s in (0 : ℝ)..1, (F ((2 * s - 1 : ℝ) : ℂ)).re) =
      ∫ s in (0 : ℝ)..1, realFullTrace d t p (m + h * (2 * s - 1)) := by
    apply intervalIntegral.integral_congr_ae
    have h1 : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [h1] with u hu1 hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact hreal_on_oo u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu1⟩
  have hSumEq : (∑ i : Fin 32, gauss32Weight i * (F ((2 * gauss32Node i - 1 : ℝ) : ℂ)).re) =
      ∑ i : Fin 32, gauss32Weight i * realFullTrace d t p (m + h * (2 * gauss32Node i - 1)) := by
    apply Finset.sum_congr rfl; intro i _
    congr 1; exact hreal_on_oo (gauss32Node i) (gauss32Node_interior i)
  rw [hIntEq, hSumEq] at hE
  have hScale : (∫ s in m - h..m + h, realFullTrace d t p s) =
      (2 * h) * (∫ u in (0 : ℝ)..1, realFullTrace d t p (m + h * (2 * u - 1))) := by
    have hjac := intervalIntegral.smul_integral_comp_mul_add (realFullTrace d t p) (a := (0 : ℝ)) (b := 1) (2 * h) (m - h)
    have h1 : (fun u : ℝ => realFullTrace d t p ((2 * h) * u + (m - h))) =
        fun u => realFullTrace d t p (m + h * (2 * u - 1)) := by funext u; congr 1; ring
    rw [h1] at hjac
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, show 2 * h + (m - h) = m + h by ring] using hjac.symm
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * h)
  rw [hScale, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
  exact hE'

/-- Gauss-32 analytic error for smooth `realReflectedTrace` on `[d - 2^(-31), d + 2^(-31)]`. -/
theorem realReflectedTrace_gauss32_error_diag_cell {d : ℝ} (hd : d ∈ Icc (5 / 2 : ℝ) 3) :
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    let δ : ℝ := (2 : ℝ) ^ (-31 : ℤ)
    |(∫ s in d - δ..d + δ, realReflectedTrace d t p s) -
      (2 * δ) * (∑ i : Fin 32, gauss32Weight i *
        realReflectedTrace d t p (d + δ * (2 * gauss32Node i - 1)))| ≤ 1 / 10 ^ 17 := by
  intro t p δ
  have hδ : 0 < (2 : ℝ) ^ (-31 : ℤ) := by positivity
  have hδ_le : (2 : ℝ) ^ (-31 : ℤ) ≤ 1 / 1000 := by norm_num
  let F := fun z : ℂ => complexRefTrace d t p ((d : ℂ) + (δ : ℂ) * z)
  have he : joukowskiPull F = complexRefTrace d t p ∘ panelJoukowski d δ := by
    funext w; unfold joukowskiPull F panelJoukowski; simp only [Function.comp_apply]; congr 1; ring
  have hpt : ∀ w ∈ unitAnnulus,
      AnalyticAt ℂ (complexRefTrace d t p) (panelJoukowski d δ w) ∧
      ‖complexRefTrace d t p (panelJoukowski d δ w)‖ ≤ 100000 := by
    intro w hw
    set z := panelJoukowski d δ w
    obtain ⟨hre_d, him_d⟩ := panelJoukowski_re_im_bounds (m := d) hδ.le hw
    change |z.re - d| ≤ 5 * δ / 4 at hre_d
    change |z.im| ≤ 3 * δ / 4 at him_d
    have hpi_gt := Real.pi_gt_d2
    have hpi_lt := Real.pi_lt_d2
    have h54 : 5 * δ / 4 ≤ 5 / 4000 := by linarith [hδ_le]
    have h34 : 3 * δ / 4 ≤ 1 / 1000 := by linarith [hδ_le]
    have hz_re_lo : 24 / 10 ≤ z.re := by linarith [(abs_le.mp hre_d).1, hd.1, h54]
    have hz_re_hi : z.re ≤ 301 / 100 := by linarith [(abs_le.mp hre_d).2, hd.2, h54]
    have hz_im_lo : |z.im| ≤ 1 / 1000 := him_d.trans h34
    have hz_strip : AdmissibleStrip z :=
      ⟨by linarith, by linarith, by linarith, by linarith, fun _ h2 => by linarith⟩
    obtain ⟨hG_anal, hG_norm, hGd_30, _, _, _⟩ := complexProfile_strip_core hz_strip
    have hG_re_lo := complexNewCenter_re_ge_neg_one hz_strip
    have hg_im : |(complexNewCenter z).im| ≤ 30 * |z.im| := (complexNewCenter_im_bounds hz_strip).1
    have hg_im_1 : |(complexNewCenter z).im| ≤ 1 := by linarith
    have hN_re : (2 : ℝ) ^ (-120 : ℤ) ≤ (complexRegN z).re := by
      have hdom : z.im ^ 2 + (complexNewCenter z).im ^ 2 / 2 ≤ (1 / 6) * z.re ^ 2 := by
        have h1 : (complexNewCenter z).im ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by
          have := abs_le.mp (hg_im.trans (by linarith : 30 * |z.im| ≤ 3 / 100)); nlinarith only [this.1, this.2]
        have h2 : z.im ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have := abs_le.mp hz_im_lo; nlinarith only [this.1, this.2]
        have h3 : (24 / 10 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith only [hz_re_lo]
        linarith only [h1, h2, h3]
      have hmin := re_cosh_sub_cos_lower (u := complexNewCenter z) (v := z)
        (by rw [abs_of_pos (by linarith)]; linarith) (by linarith) hg_im_1 hdom
      have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * z.re ^ 2) (1 / 2) := by
        apply le_min
        · have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * (24 / 10 : ℝ) ^ 2 := by norm_num
          have h3 : (24 / 10 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith only [hz_re_lo]
          exact hnum.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
        · norm_num
      exact hlo2.trans hmin
    have hDp_re : (2 : ℝ) ^ (-120 : ℤ) ≤ (complexRefD d t z).re := by
      have hcos_eq : Complex.cos (z + (d : ℂ)) = Complex.cos (z + (d : ℂ) - (2 * Real.pi : ℂ)) := by
        have : z + (d : ℂ) = (z + (d : ℂ) - (2 * Real.pi : ℂ)) + 2 * (Real.pi : ℂ) := by ring
        conv_lhs => rw [this]; exact Complex.cos_add_two_pi _
      unfold complexRefD; rw [hcos_eq]
      set v := z + (d : ℂ) - (2 * Real.pi : ℂ)
      have hv_re : v.re = z.re + d - 2 * Real.pi := by simp [v]
      have hv_im : v.im = z.im := by simp [v]
      have hv_neg : v.re ≤ -(1 / 5 : ℝ) := by rw [hv_re]; linarith [hd.2]
      have hv_pi : |v.re| ≤ Real.pi := by rw [abs_of_neg (by linarith), hv_re]; linarith [hd.1]
      have htg_im : ((t : ℂ) - complexNewCenter z).im = -(complexNewCenter z).im := by simp
      have hdom : v.im ^ 2 + ((t : ℂ) - complexNewCenter z).im ^ 2 / 2 ≤ (1 / 6) * v.re ^ 2 := by
        rw [hv_im, htg_im, neg_sq]
        have h1 : (complexNewCenter z).im ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by
          have := abs_le.mp (hg_im.trans (by linarith : 30 * |z.im| ≤ 3 / 100)); nlinarith only [this.1, this.2]
        have h2 : z.im ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have := abs_le.mp hz_im_lo; nlinarith only [this.1, this.2]
        have h3 : (1 / 25 : ℝ) ≤ v.re ^ 2 := by nlinarith only [hv_neg]
        linarith only [h1, h2, h3]
      have hmin := re_cosh_sub_cos_lower (u := (t : ℂ) - complexNewCenter z) (v := v)
        hv_pi (by rw [hv_im]; linarith) (by rw [htg_im, abs_neg]; exact hg_im_1) hdom
      have hlo2 : (2 : ℝ) ^ (-120 : ℤ) ≤ min ((1 / 30 : ℝ) * v.re ^ 2) (1 / 2) := by
        apply le_min
        · have hnum : (2 : ℝ) ^ (-120 : ℤ) ≤ (1 / 30 : ℝ) * (1 / 25 : ℝ) := by norm_num
          have h3 : (1 / 25 : ℝ) ≤ v.re ^ 2 := by nlinarith only [hv_neg]
          exact hnum.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
        · norm_num
      exact hlo2.trans hmin
    have hd_oo : d ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have ht_rng : 0 ≤ t ∧ t ≤ 16 := by
      have hg := newCenter_goodProfile 0 (by simp [radius])
      exact ⟨hg.nonneg d ⟨hd_oo.1, hd_oo.2.le⟩, by linarith [hg.cap d ⟨hd_oo.1, hd_oo.2.le⟩]⟩
    have hp_bd : |p| ≤ 22 := initial_real_slope_bound hd_oo
    have hN_slit : complexRegN z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hN_re))
    have hDp_slit : complexRefD d t z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hDp_re))
    constructor
    · exact complexRefTrace_analyticAt hG_anal hN_slit hDp_slit
    · have hz_norm : ‖z‖ ≤ 4 := by
        have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have h2 : z.re ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by nlinarith only [hz_re_lo, hz_re_hi]
        have h3 : z.im ^ 2 ≤ 1 := by have := abs_le.mp hz_im_lo; nlinarith only [this.1, this.2]
        nlinarith only [h1, h2, h3, norm_nonneg z]
      have ht_norm : ‖(t : ℂ)‖ ≤ 16 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_rng.1]; exact ht_rng.2
      have hp_norm : ‖(p : ℂ)‖ ≤ 22 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hp_bd
      have hd_norm : ‖(d : ℂ)‖ ≤ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hd.1])]; exact hd.2
      have hN_log : ‖Complex.log (complexRegN z)‖ ≤ 130 :=
        complex_log_cosh_sub_cos_cap (by linarith) (by linarith) hN_re
      have hDp_log : ‖Complex.log (complexRefD d t z)‖ ≤ 130 :=
        complex_log_cosh_sub_cos_cap ((norm_sub_le _ _).trans (by linarith))
          ((norm_add_le _ _).trans (by linarith)) hDp_re
      have hexp : ‖Complex.exp (-complexNewCenter z)‖ ≤ 3 := by
        rw [Complex.norm_exp, Complex.neg_re]
        exact (Real.exp_le_exp.mpr (by linarith [hG_re_lo])).trans exp_one_le_three
      unfold complexRefTrace; rw [norm_mul, norm_mul]
      have h1 : ‖deriv complexNewCenter z + (p : ℂ)‖ ≤ 52 := (norm_add_le _ _).trans (by linarith)
      have h2 : ‖Complex.log (complexRefD d t z) - Complex.log (complexRegN z) - (t : ℂ)‖ ≤ 276 :=
        (norm_sub_le _ _).trans (by linarith [norm_sub_le (Complex.log (complexRefD d t z)) (Complex.log (complexRegN z))])
      exact (mul_le_mul (mul_le_mul hexp h1 (norm_nonneg _) (by norm_num)) h2
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hA : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus := by
    rw [he]; intro w hw
    have hw0 : w ≠ 0 := by intro h0; exact hw.2 (h0.symm ▸ mem_ball_self (by norm_num))
    exact (hpt w hw).1.comp (panelJoukowski_analyticAt hw0)
  have hM : ∀ w ∈ unitAnnulus, ‖joukowskiPull F w‖ ≤ 100000 := by
    intro w hw; rw [he]; exact (hpt w hw).2
  have hEq : ∀ u ∈ Icc (0 : ℝ) 1,
      (F ((2 * u - 1 : ℝ) : ℂ)).re = realReflectedTrace d t p (d + δ * (2 * u - 1)) := by
    intro u hu
    have hs_oo : d + δ * (2 * u - 1) ∈ Ioo (0 : ℝ) Real.pi := by
      have h1 : -1 ≤ 2 * u - 1 := by linarith [hu.1]
      have h2 : 2 * u - 1 ≤ 1 := by linarith [hu.2]
      have h3 : -(1 / 1000 : ℝ) ≤ δ * (2 * u - 1) := by
        have hδ' : 0 < δ := hδ
        have hδ_le' : δ ≤ 1 / 1000 := hδ_le
        nlinarith only [h1, h2, hδ', hδ_le']
      have h4 : δ * (2 * u - 1) ≤ 1 / 1000 := by
        have hδ' : 0 < δ := hδ
        have hδ_le' : δ ≤ 1 / 1000 := hδ_le
        nlinarith only [h1, h2, hδ', hδ_le']
      exact ⟨lt_of_lt_of_le (by norm_num) (add_le_add hd.1 h3),
        lt_of_le_of_lt (add_le_add hd.2 h4) (by linarith [Real.pi_gt_d2])⟩
    have hN : 0 ≤ kernelN (d + δ * (2 * u - 1)) (initialNewtonProfile (d + δ * (2 * u - 1))) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 / Real.pi ^ 2) * (d + δ * (2 * u - 1)) ^ 2)
        (kernelN_angular_minorant (by rw [abs_of_pos hs_oo.1]; exact hs_oo.2.le))
    have hDp : 0 ≤ kernelDplus d t (d + δ * (2 * u - 1)) (initialNewtonProfile (d + δ * (2 * u - 1))) := by
      unfold kernelDplus; linarith [Real.cos_le_one (d + δ * (2 * u - 1) + d),
        Real.one_le_cosh (t - initialNewtonProfile (d + δ * (2 * u - 1)))]
    unfold F
    have hc : ((d : ℂ) + (δ : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) = ((d + δ * (2 * u - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, complexRefTrace_real hs_oo hN hDp]
  have hcontF : ContinuousOn (fun u : ℝ => (F ((2 * u - 1 : ℝ) : ℂ)).re) (Icc 0 1) := by
    intro u hu
    let θ := Real.arccos (2 * u - 1)
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := by simp [w, Complex.norm_exp_ofReal_mul_I]
    have hw_mem : w ∈ unitAnnulus :=
      unitAnnulus_mem_of_norm (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num)
    have hpw : panelJoukowski d δ w = ((d : ℂ) + (δ : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) := by
      unfold panelJoukowski
      have hcos : (w + w⁻¹) / 2 = ((2 * u - 1 : ℝ) : ℂ) := by
        have hw_inv : w⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
          dsimp [w]; rw [← Complex.exp_neg]; congr 1; ring
        rw [hw_inv, show (w + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 = Complex.cos (θ : ℂ) by
          dsimp [w]; rw [Complex.cos, neg_mul]]
        rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [hu.1]) (by linarith [hu.2])]
      rw [mul_div_assoc, hcos]
    have hAn : AnalyticAt ℂ (complexRefTrace d t p) ((d : ℂ) + (δ : ℂ) * ((2 * u - 1 : ℝ) : ℂ)) :=
      hpw ▸ (hpt w hw_mem).1
    have hc1 : ContinuousAt (fun s : ℝ => ((d : ℂ) + (δ : ℂ) * ((2 * s - 1 : ℝ) : ℂ))) u := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => complexRefTrace d t p ((d : ℂ) + (δ : ℂ) * ((2 * s - 1 : ℝ) : ℂ))) u :=
      ContinuousAt.comp (g := complexRefTrace d t p)
        (f := fun s : ℝ => (d : ℂ) + (δ : ℂ) * ((2 * s - 1 : ℝ) : ℂ)) hAn.continuousAt hc1
    exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt
  have hi : IntervalIntegrable (fun s : ℝ => (F ((2 * s - 1 : ℝ) : ℂ)).re) volume 0 1 :=
    hcontF.intervalIntegrable_of_Icc zero_le_one
  have hE := gauss32_analytic_error hA hM hi
  have hIntEq : (∫ s in (0 : ℝ)..1, (F ((2 * s - 1 : ℝ) : ℂ)).re) =
      ∫ s in (0 : ℝ)..1, realReflectedTrace d t p (d + δ * (2 * s - 1)) := by
    apply intervalIntegral.integral_congr
    intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu; exact hEq u hu
  have hSumEq : (∑ i : Fin 32, gauss32Weight i * (F ((2 * gauss32Node i - 1 : ℝ) : ℂ)).re) =
      ∑ i : Fin 32, gauss32Weight i * realReflectedTrace d t p (d + δ * (2 * gauss32Node i - 1)) := by
    apply Finset.sum_congr rfl; intro i _
    congr 1; exact hEq (gauss32Node i) ⟨(gauss32Node_interior i).1.le, (gauss32Node_interior i).2.le⟩
  rw [hIntEq, hSumEq] at hE
  have hScale : (∫ s in d - δ..d + δ, realReflectedTrace d t p s) =
      (2 * δ) * (∫ u in (0 : ℝ)..1, realReflectedTrace d t p (d + δ * (2 * u - 1))) := by
    have hjac := intervalIntegral.smul_integral_comp_mul_add (realReflectedTrace d t p) (a := (0 : ℝ)) (b := 1) (2 * δ) (d - δ)
    have h1 : (fun u : ℝ => realReflectedTrace d t p ((2 * δ) * u + (d - δ))) =
        fun u => realReflectedTrace d t p (d + δ * (2 * u - 1)) := by funext u; congr 1; ring
    rw [h1] at hjac
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, show 2 * δ + (d - δ) = d + δ by ring] using hjac.symm
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * δ)
  rw [hScale, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
  exact hE'.trans (by norm_num [δ])

#print axioms realFullTrace_gauss32_error_cell
#print axioms realReflectedTrace_gauss32_error_diag_cell

end VortexM2
