import VortexM2.FarModulusBounds
import VortexM2.NearBoundaryModulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

open Set MeasureTheory
namespace VortexM2

/-! # Far-source kernel derivative bounds and integrals (`thm:moduli` Step 3, wide-cone `m = 2`)

This module proves the quantitative far-source (`4 d ≤ s ≤ π`, `0 < d ≤ π / 4`) bounds via the
holomorphic cotangent function `F(z) = cosh(z / 2) / sinh(z / 2)`:
- `‖F'(z)‖ = 1 / kernelN α v ≤ 9 / s²`
- `‖F''(z)‖ ≤ 102 / s³` (for `|v| ≤ 33 / 10`)
- Pointwise far bounds: `|ΔW| ≤ r d (6 + 48 / s)`, `|W₀| ≤ 12 d + 20 d / s`,
  `|ΔK| ≤ r d (42 d / s² + 13 d + 9 d / s) + r s (552 d² / s³ + 23 d² / s²)`,
  `|K₀| ≤ d² (45 / s² + 12 + 8 / s)`.
- Far-source integral caps (`far_boundary_integrals_wide`):
  multiplier `6 r + 10 r = 16 r`, source `61 r + 25 r = 86 r`, total `102 r`.
-/

/-- Holomorphic cotangent `F(z) = cosh(z / 2) / sinh(z / 2)` whose real part is `∂_v log N(α, v)`. -/
noncomputable def farCotH (z : ℂ) : ℂ := Complex.cosh (z / 2) / Complex.sinh (z / 2)

/-- Exact modulus squared `‖Complex.sinh ((v + i α) / 2)‖² = kernelN α v / 2`. -/
theorem norm_sq_sinh_half (v α : ℝ) :
    ‖Complex.sinh (((v : ℂ) + (α : ℂ) * Complex.I) / 2)‖ ^ 2 = kernelN α v / 2 := by
  have h1 : (((v : ℂ) + (α : ℂ) * Complex.I) / 2) = ((v / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.sinh (v / 2 : ℝ) * Complex.cos (α / 2 : ℝ) +
      Complex.cosh (v / 2 : ℝ) * (Complex.sin (α / 2 : ℝ) * Complex.I)).re =
      Real.sinh (v / 2) * Real.cos (α / 2) := by
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (Complex.sinh (v / 2 : ℝ) * Complex.cos (α / 2 : ℝ) +
      Complex.cosh (v / 2 : ℝ) * (Complex.sin (α / 2 : ℝ) * Complex.I)).im =
      Real.cosh (v / 2) * Real.sin (α / 2) := by
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, him]
  have hch : Real.cosh v = 1 + 2 * Real.sinh (v / 2) ^ 2 := by
    have := Real.cosh_two_mul (v / 2)
    have hsq := Real.cosh_sq (v / 2)
    rw [show 2 * (v / 2) = v by ring] at this
    linarith
  have hcs : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul (α / 2)
    have hsq := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    linarith
  have hsq1 := Real.cosh_sq (v / 2)
  have hsq2 := Real.sin_sq_add_cos_sq (α / 2)
  unfold kernelN
  nlinarith

/-- Exact modulus squared `‖Complex.cosh ((v + i α) / 2)‖² = cosh(v / 2)² - sin(α / 2)² ≤ cosh(v / 2)²`. -/
theorem norm_cosh_half_le (v α : ℝ) :
    ‖Complex.cosh (((v : ℂ) + (α : ℂ) * Complex.I) / 2)‖ ≤ Real.cosh (v / 2) := by
  have h1 : (((v : ℂ) + (α : ℂ) * Complex.I) / 2) = ((v / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  have hsq : ‖Complex.cosh (v / 2 : ℝ) * Complex.cos (α / 2 : ℝ) +
      Complex.sinh (v / 2 : ℝ) * (Complex.sin (α / 2 : ℝ) * Complex.I)‖ ^ 2 ≤ Real.cosh (v / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.cosh (v / 2 : ℝ) * Complex.cos (α / 2 : ℝ) +
        Complex.sinh (v / 2 : ℝ) * (Complex.sin (α / 2 : ℝ) * Complex.I)).re =
        Real.cosh (v / 2) * Real.cos (α / 2) := by
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (Complex.cosh (v / 2 : ℝ) * Complex.cos (α / 2 : ℝ) +
        Complex.sinh (v / 2 : ℝ) * (Complex.sin (α / 2 : ℝ) * Complex.I)).im =
        Real.sinh (v / 2) * Real.sin (α / 2) := by
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, him]
    have hsq1 := Real.cosh_sq (v / 2)
    have hsq2 := Real.sin_sq_add_cos_sq (α / 2)
    nlinarith [sq_nonneg (Real.sin (α / 2))]
  exact le_of_sq_le_sq hsq (Real.cosh_pos _).le

/-- Exact real and imaginary parts of `farCotH (v + i α)`:
`re = sinh v / N(α, v)` and `im = -sin α / N(α, v)`. -/
theorem farCotH_re_im {v α : ℝ} (hN : kernelN α v ≠ 0) :
    (farCotH ((v : ℂ) + (α : ℂ) * Complex.I)).re = Real.sinh v / kernelN α v ∧
    (farCotH ((v : ℂ) + (α : ℂ) * Complex.I)).im = -(Real.sin α / kernelN α v) := by
  unfold farCotH
  set z : ℂ := ((v : ℂ) + (α : ℂ) * Complex.I) / 2
  have hz : z = ((v / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]; push_cast; ring
  have hnsq : Complex.normSq (Complex.sinh z) = kernelN α v / 2 := by
    rw [← Complex.sq_norm]; exact norm_sq_sinh_half v α
  have hsh_re : (Complex.sinh z).re = Real.sinh (v / 2) * Real.cos (α / 2) := by
    rw [hz, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsh_im : (Complex.sinh z).im = Real.cosh (v / 2) * Real.sin (α / 2) := by
    rw [hz, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hch_re : (Complex.cosh z).re = Real.cosh (v / 2) * Real.cos (α / 2) := by
    rw [hz, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hch_im : (Complex.cosh z).im = Real.sinh (v / 2) * Real.sin (α / 2) := by
    rw [hz, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsh2 : Real.sinh v = 2 * Real.sinh (v / 2) * Real.cosh (v / 2) := by
    have := Real.sinh_two_mul (v / 2)
    rw [show 2 * (v / 2) = v by ring] at this
    exact this
  have hsn2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have := Real.sin_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    exact this
  have hcsq := Real.sin_sq_add_cos_sq (α / 2)
  have hchsq := Real.cosh_sq (v / 2)
  rw [Complex.div_re, Complex.div_im, hnsq, hsh_re, hsh_im, hch_re, hch_im]
  constructor
  · field_simp [hN]
    have h1 : Real.cosh (v / 2) * Real.cos (α / 2) * (Real.sinh (v / 2) * Real.cos (α / 2)) * 2 +
        Real.sinh (v / 2) * Real.sin (α / 2) * (Real.cosh (v / 2) * Real.sin (α / 2)) * 2 =
        2 * Real.sinh (v / 2) * Real.cosh (v / 2) * (Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2) := by ring
    rw [h1, hcsq, mul_one, ← hsh2]
  · field_simp [hN]
    have h1 : Real.sinh (v / 2) * Real.sin (α / 2) * (Real.sinh (v / 2) * Real.cos (α / 2)) * 2 -
        Real.cosh (v / 2) * Real.cos (α / 2) * (Real.cosh (v / 2) * Real.sin (α / 2)) * 2 =
        -(2 * Real.sin (α / 2) * Real.cos (α / 2)) * (Real.cosh (v / 2) ^ 2 - Real.sinh (v / 2) ^ 2) := by ring
    have hsub : Real.cosh (v / 2) ^ 2 - Real.sinh (v / 2) ^ 2 = 1 := by linarith [hchsq]
    rw [h1, hsub, mul_one, ← hsn2]

/-- First complex derivative of `farCotH`: `F'(z) = -1 / (2 * sinh(z / 2)²)`. -/
theorem farCotH_hasDerivAt {z : ℂ} (hsh : Complex.sinh (z / 2) ≠ 0) :
    HasDerivAt farCotH (-1 / (2 * Complex.sinh (z / 2) ^ 2)) z := by
  unfold farCotH
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := by
    simpa using (hasDerivAt_id z).div_const (2 : ℂ)
  have hch : HasDerivAt (fun w : ℂ => Complex.cosh (w / 2)) (Complex.sinh (z / 2) * (1 / 2)) z := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_cosh (z / 2)).comp z hd
  have hshd : HasDerivAt (fun w : ℂ => Complex.sinh (w / 2)) (Complex.cosh (z / 2) * (1 / 2)) z := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_sinh (z / 2)).comp z hd
  convert hch.div hshd hsh using 1
  have hsq : Complex.cosh (z / 2) ^ 2 - Complex.sinh (z / 2) ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq _
  field_simp [hsh]
  linear_combination hsq

/-- Second complex derivative of `farCotH`: `F''(z) = cosh(z / 2) / (2 * sinh(z / 2)³)`. -/
theorem farCotH_deriv_hasDerivAt {z : ℂ} (hsh : Complex.sinh (z / 2) ≠ 0) :
    HasDerivAt (fun w : ℂ => -1 / (2 * Complex.sinh (w / 2) ^ 2))
      (Complex.cosh (z / 2) / (2 * Complex.sinh (z / 2) ^ 3)) z := by
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := by
    simpa using (hasDerivAt_id z).div_const (2 : ℂ)
  have hshd : HasDerivAt (fun w : ℂ => Complex.sinh (w / 2)) (Complex.cosh (z / 2) * (1 / 2)) z := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_sinh (z / 2)).comp z hd
  have hpow : HasDerivAt (fun w : ℂ => Complex.sinh (w / 2) ^ 2)
      (2 * Complex.sinh (z / 2) ^ 1 * (Complex.cosh (z / 2) * (1 / 2))) z := by
    simpa using hshd.pow 2
  have hden : HasDerivAt (fun w : ℂ => 2 * Complex.sinh (w / 2) ^ 2)
      (2 * (2 * Complex.sinh (z / 2) ^ 1 * (Complex.cosh (z / 2) * (1 / 2)))) z :=
    hpow.const_mul 2
  have hden_ne : 2 * Complex.sinh (z / 2) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hsh)
  convert (hasDerivAt_const z (-1 : ℂ)).div hden hden_ne using 1
  field_simp [hsh]
  ring

/-- Elementary bound `cosh (33 / 20) ≤ 11 / 4`. -/
private theorem cosh_33_20_le : Real.cosh (33 / 20 : ℝ) ≤ 11 / 4 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (33 / 40 : ℝ) ≤ 229 / 100 := by
    have hb := Real.exp_bound' (x := (33 / 40 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 8, (33 / 40 : ℝ) ^ i / i.factorial) +
        (33 / 40 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) ≤ 229 / 100 := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hb.trans (by simpa [Nat.succ_eq_add_one] using hnum)
  have h2 : Real.exp (33 / 20 : ℝ) ≤ (229 / 100 : ℝ) ^ 2 := by
    have heq : (33 / 20 : ℝ) = (33 / 40 : ℝ) + (33 / 40 : ℝ) := by norm_num
    rw [heq, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have hneg : Real.exp (-(33 / 20 : ℝ)) ≤ 1 / 5 := by
    rw [Real.exp_neg]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 33 / 20 by norm_num) 6
    have hlo : (5 : ℝ) ≤ ∑ i ∈ Finset.range 6, (33 / 20 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    have hge : (5 : ℝ) ≤ Real.exp (33 / 20 : ℝ) := hlo.trans hs
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5) hge
    norm_num at hinv ⊢
    linarith
  linarith

/-- For `0 < d`, `4 d ≤ s ≤ π`, `τ ∈ [0, 1]`, both `s - τ d` and `s + τ d` satisfy `1 / kernelN α v ≤ 9 / s²`
and `‖sinh((v + i α)/2)‖ ≥ 3 s / (4 π)`. -/
theorem far_segment_kernelN_bound {d s τ v : ℝ}
    (hd : 0 < d) (hs4 : 4 * d ≤ s) (hsπ : s ≤ Real.pi)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    1 / kernelN (s - τ * d) v ≤ 9 / s ^ 2 ∧
    1 / kernelN (s + τ * d) v ≤ 9 / s ^ 2 ∧
    (3 * s) / (4 * Real.pi) ≤ ‖Complex.sinh (((v : ℂ) + ((s - τ * d : ℝ) : ℂ) * Complex.I) / 2)‖ ∧
    (3 * s) / (4 * Real.pi) ≤ ‖Complex.sinh (((v : ℂ) + ((s + τ * d : ℝ) : ℂ) * Complex.I) / 2)‖ := by
  have hs : 0 < s := by linarith
  have hτd_nn : 0 ≤ τ * d := mul_nonneg hτ0 hd.le
  have hτd_le : τ * d ≤ d := mul_le_of_le_one_left hd.le hτ1
  have hm_lo : (3 / 4 : ℝ) * s ≤ |s - τ * d| := by
    rw [abs_of_pos (by linarith)]; linarith
  have hm_hi : |s - τ * d| ≤ Real.pi := by
    rw [abs_of_pos (by linarith)]; linarith
  have hN_minus : 1 / kernelN (s - τ * d) v ≤ 9 / s ^ 2 := far_hessian_bound hs hm_lo hm_hi
  have hN_minus_lo : (9 / (8 * Real.pi ^ 2)) * s ^ 2 ≤ kernelN (s - τ * d) v := by
    have h1 := kernelN_angular_minorant (s := s - τ * d) (y := v) hm_hi
    have h2 : ((3 / 4 : ℝ) * s) ^ 2 ≤ (s - τ * d) ^ 2 := by
      rw [← sq_abs (s - τ * d)]; exact pow_le_pow_left₀ (by positivity) hm_lo 2
    have heq : (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * s) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)]
  have hN_plus_pair : 1 / kernelN (s + τ * d) v ≤ 9 / s ^ 2 ∧
      (9 / (8 * Real.pi ^ 2)) * s ^ 2 ≤ kernelN (s + τ * d) v := by
    by_cases hsp : s + τ * d ≤ Real.pi
    · have hp_lo : (3 / 4 : ℝ) * s ≤ |s + τ * d| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hp_hi : |s + τ * d| ≤ Real.pi := by
        rw [abs_of_pos (by linarith)]; exact hsp
      have h1 := kernelN_angular_minorant (s := s + τ * d) (y := v) hp_hi
      have h2 : ((3 / 4 : ℝ) * s) ^ 2 ≤ (s + τ * d) ^ 2 := by
        rw [← sq_abs (s + τ * d)]; exact pow_le_pow_left₀ (by positivity) hp_lo 2
      have heq : (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * s) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 := by
        field_simp [Real.pi_pos.ne']; ring
      exact ⟨far_hessian_bound hs hp_lo hp_hi,
        by linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)]⟩
    · push_neg at hsp
      have hper : kernelN (s + τ * d) v = kernelN (2 * Real.pi - (s + τ * d)) v := by
        unfold kernelN; rw [Real.cos_two_pi_sub]
      rw [hper]
      have hpos : 0 < 2 * Real.pi - (s + τ * d) := by linarith
      have hp_lo : (3 / 4 : ℝ) * s ≤ |2 * Real.pi - (s + τ * d)| := by
        rw [abs_of_pos hpos]; linarith
      have hp_hi : |2 * Real.pi - (s + τ * d)| ≤ Real.pi := by
        rw [abs_of_pos hpos]; linarith
      have h1 := kernelN_angular_minorant (s := 2 * Real.pi - (s + τ * d)) (y := v) hp_hi
      have h2 : ((3 / 4 : ℝ) * s) ^ 2 ≤ (2 * Real.pi - (s + τ * d)) ^ 2 := by
        rw [← sq_abs (2 * Real.pi - (s + τ * d))]; exact pow_le_pow_left₀ (by positivity) hp_lo 2
      have heq : (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * s) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 := by
        field_simp [Real.pi_pos.ne']; ring
      exact ⟨far_hessian_bound hs hp_lo hp_hi,
        by linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)]⟩
  have hsh_m : (3 * s) / (4 * Real.pi) ≤ ‖Complex.sinh (((v : ℂ) + ((s - τ * d : ℝ) : ℂ) * Complex.I) / 2)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_sinh_half]
    have heq : ((3 * s) / (4 * Real.pi)) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hsh_p : (3 * s) / (4 * Real.pi) ≤ ‖Complex.sinh (((v : ℂ) + ((s + τ * d : ℝ) : ℂ) * Complex.I) / 2)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_sinh_half]
    have heq : ((3 * s) / (4 * Real.pi)) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith [hN_plus_pair.2]
  exact ⟨hN_minus, hN_plus_pair.1, hsh_m, hsh_p⟩

/-- Bound on `‖F''(v + i α)‖ ≤ 102 / s³` whenever `|v| ≤ 33 / 10` and `‖sinh((v + i α)/2)‖ ≥ 3 s / (4 π)`. -/
theorem farCotH_second_deriv_bound {v α s : ℝ}
    (hs : 0 < s) (hv : |v| ≤ 33 / 10)
    (hsh : (3 * s) / (4 * Real.pi) ≤ ‖Complex.sinh (((v : ℂ) + (α : ℂ) * Complex.I) / 2)‖) :
    ‖Complex.cosh (((v : ℂ) + (α : ℂ) * Complex.I) / 2) /
      (2 * Complex.sinh (((v : ℂ) + (α : ℂ) * Complex.I) / 2) ^ 3)‖ ≤ 102 / s ^ 3 := by
  set z : ℂ := ((v : ℂ) + (α : ℂ) * Complex.I) / 2
  have hsh_pos : 0 < ‖Complex.sinh z‖ := lt_of_lt_of_le (by positivity) hsh
  have hch_le : ‖Complex.cosh z‖ ≤ 11 / 4 := by
    have h1 := norm_cosh_half_le v α
    have hv2 : |v / 2| ≤ 33 / 20 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h2 : Real.cosh (v / 2) ≤ Real.cosh (33 / 20) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 33 / 20)]
      exact hv2
    exact h1.trans (h2.trans cosh_33_20_le)
  have hsh3 : ((3 * s) / (4 * Real.pi)) ^ 3 ≤ ‖Complex.sinh z‖ ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsh 3
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  have hstep1 : ‖Complex.cosh z‖ / (2 * ‖Complex.sinh z‖ ^ 3) ≤
      (11 / 4) / (2 * ((3 * s) / (4 * Real.pi)) ^ 3) :=
    div_le_div₀ (by norm_num) hch_le (by positivity) (mul_le_mul_of_nonneg_left hsh3 (by norm_num))
  have hstep2 : (11 / 4) / (2 * ((3 * s) / (4 * Real.pi)) ^ 3) ≤ 102 / s ^ 3 := by
    have heq : (11 / 4) / (2 * ((3 * s) / (4 * Real.pi)) ^ 3) =
        ((11 * 8 * Real.pi ^ 3) / 27) / s ^ 3 := by
      field_simp [hs.ne', Real.pi_pos.ne']; ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi3 : Real.pi ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
    norm_num at hpi3
    linarith
  exact hstep1.trans hstep2

/-- Exact 2nd-order Taylor integral remainder for a `C²` real function `g` on `[0, 1]`:
`|g(1) - g(0) - g'(0)| ≤ M / 2` whenever `|g''(τ)| ≤ M` on `[0, 1]`. -/
theorem taylor2_bound_unit {g g' g'' : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ)
    (hg2 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' τ) τ)
    (hg2_cont : ContinuousOn g'' (Icc 0 1))
    (hg2_bound : ∀ τ ∈ Icc (0 : ℝ) 1, |g'' τ| ≤ M) :
    |g 1 - g 0 - g' 0| ≤ M / 2 := by
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g t + (1 - t) * g' t) ((1 - τ) * g'' τ) τ := by
    intro τ hτ
    have h1 := hg1 τ hτ
    have h2 := ((hasDerivAt_id τ).const_sub (1 : ℝ)).mul (hg2 τ hτ)
    convert h1.add h2 using 1
    simp only [id]; ring
  have hcont : ContinuousOn (fun τ => (1 - τ) * g'' τ) (Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul hg2_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ => hderiv τ (by rwa [uIcc_of_le zero_le_one] at hτ))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have heq : g 1 - g 0 - g' 0 = ∫ τ in (0 : ℝ)..1, (1 - τ) * g'' τ := by
    have h1 : (g 1 + (1 - 1) * g' 1) - (g 0 + (1 - 0) * g' 0) = g 1 - g 0 - g' 0 := by ring
    linarith
  rw [heq]
  have habs : |∫ τ in (0 : ℝ)..1, (1 - τ) * g'' τ| ≤ ∫ τ in (0 : ℝ)..1, |(1 - τ) * g'' τ| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hmono : (∫ τ in (0 : ℝ)..1, |(1 - τ) * g'' τ|) ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * M := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
    intro τ hτ
    rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
    exact mul_le_mul_of_nonneg_left (hg2_bound τ hτ) (by linarith [hτ.2])
  have heval : (∫ τ in (0 : ℝ)..1, (1 - τ) * M) = M / 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  exact habs.trans (hmono.trans_eq heval)

set_option maxHeartbeats 600000 in
/-- Far-source pointwise derivative bounds on `W` and `K` (`sec3_newton_modulus.tex` Step 3(a)–(d))
for `0 < d`, `4 d ≤ s ≤ π`, `0 ≤ t ≤ (21/10) d`, `0 ≤ y ≤ 33/10`:
1. `|W_t| ≤ 6 + 6 / s`
2. `|W_y| = |W_t - 2 U| ≤ 42 d / s²`
3. `|K_t| ≤ 42 d / s² + 13 d + 9 d / s`
4. `|K_y| ≤ 552 d² / s³ + 23 d² / s²`. -/
theorem far_kernel_deriv_bounds_wide {d s t y : ℝ}
    (hd : 0 < d) (hs4 : 4 * d ≤ s) (hsπ : s ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht_cone : t ≤ (21 / 10 : ℝ) * d)
    (hy0 : 0 ≤ y) (hy_cap : y ≤ 33 / 10) :
    let Wt := 2 - kernelPairSlope d t s y
    let Wy := 2 * Real.sinh y / kernelN s y + kernelPairSlope d t s y
    let Kt := Wt - 2 * Real.exp (-t) * kernelU s y
    let Ky := Wy - 2 * correctionH t * ((1 - Real.cosh y * Real.cos s) / kernelN s y ^ 2)
    |Wt| ≤ 6 + 6 / s ∧
    |Wy| ≤ 42 * d / s ^ 2 ∧
    |Kt| ≤ 42 * d / s ^ 2 + 13 * d + 9 * d / s ∧
    |Ky| ≤ 552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2 := by
  intro Wt Wy Kt Ky
  have hs : 0 < s := by linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht_cap : t ≤ 33 / 10 := by nlinarith
  have hv_seg : ∀ τ ∈ Icc (0 : ℝ) 1, |y - τ * t| ≤ 33 / 10 := by
    intro τ hτ
    have hτt0 : 0 ≤ τ * t := mul_nonneg hτ.1 ht0
    have hτt1 : τ * t ≤ t := mul_le_of_le_one_left ht0 hτ.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hN0_pos : 0 < kernelN s y := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs) (by norm_num))
    (kernelN_ge_sq_div_five (by rw [abs_of_pos hs]; exact hsπ))
  have hseg1 := far_segment_kernelN_bound hd hs4 hsπ zero_le_one le_rfl (v := y - t)
  have hNm_pos : 0 < kernelDminus d t s y := by
    change 0 < kernelN (s - d) (t - y)
    rw [show kernelN (s - d) (t - y) = kernelN (s - 1 * d) (y - t) by
      unfold kernelN; rw [one_mul, ← Real.cosh_neg, neg_sub]]
    by_contra hle; push_neg at hle
    have hNnn : 0 ≤ kernelN (s - 1 * d) (y - t) := by
      unfold kernelN; linarith [Real.one_le_cosh (y - t), Real.cos_le_one (s - 1 * d)]
    have hNz : kernelN (s - 1 * d) (y - t) = 0 := le_antisymm hle hNnn
    have hsh := hseg1.2.2.1
    have hsq := norm_sq_sinh_half (y - t) (s - 1 * d)
    rw [hNz, zero_div] at hsq
    have hpos : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
    have hle2 := pow_le_pow_left₀ (by positivity) hsh 2
    linarith
  have hNp_pos : 0 < kernelDplus d t s y := by
    change 0 < kernelN (s + d) (t - y)
    rw [show kernelN (s + d) (t - y) = kernelN (s + 1 * d) (y - t) by
      unfold kernelN; rw [one_mul, ← Real.cosh_neg, neg_sub]]
    by_contra hle; push_neg at hle
    have hNnn : 0 ≤ kernelN (s + 1 * d) (y - t) := by
      unfold kernelN; linarith [Real.one_le_cosh (y - t), Real.cos_le_one (s + 1 * d)]
    have hNz : kernelN (s + 1 * d) (y - t) = 0 := le_antisymm hle hNnn
    have hsh := hseg1.2.2.2
    have hsq := norm_sq_sinh_half (y - t) (s + 1 * d)
    rw [hNz, zero_div] at hsq
    have hpos : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
    have hle2 := pow_le_pow_left₀ (by positivity) hsh 2
    linarith
  -- Complex path z_±(τ) = (y - τ t) + i (s ± τ d)
  let z0 : ℂ := (y : ℂ) + (s : ℂ) * Complex.I
  let wm : ℂ := (-t : ℝ) + (-d : ℝ) * Complex.I
  let wp : ℂ := (-t : ℝ) + (d : ℝ) * Complex.I
  have hwm_sq : ‖wm‖ ^ 2 = t ^ 2 + d ^ 2 := by
    dsimp only [wm]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hwp_sq : ‖wp‖ ^ 2 = t ^ 2 + d ^ 2 := by
    dsimp only [wp]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have htd_sq : t ^ 2 + d ^ 2 ≤ (541 / 100 : ℝ) * d ^ 2 := by
    have ht2 : t ^ 2 ≤ ((21 / 10 : ℝ) * d) ^ 2 := pow_le_pow_left₀ ht0 ht_cone 2
    nlinarith
  have hwm_le : ‖wm‖ ≤ (7 / 3 : ℝ) * d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hwm_sq]; nlinarith [sq_nonneg d]
  have hwp_le : ‖wp‖ ≤ (7 / 3 : ℝ) * d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hwp_sq]; nlinarith [sq_nonneg d]
  -- Identities for z0 + τ * wm and z0 + τ * wp
  have hzm_eq : ∀ τ : ℝ, z0 + (τ : ℂ) * wm = ((y - τ * t : ℝ) : ℂ) + ((s - τ * d : ℝ) : ℂ) * Complex.I := by
    intro τ; dsimp only [z0, wm]; push_cast; ring
  have hzp_eq : ∀ τ : ℝ, z0 + (τ : ℂ) * wp = ((y - τ * t : ℝ) : ℂ) + ((s + τ * d : ℝ) : ℂ) * Complex.I := by
    intro τ; dsimp only [z0, wp]; push_cast; ring
  -- Nonvanishing of sinh along both segments
  have hsh_m_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ≠ 0 := by
    intro τ hτ
    rw [hzm_eq τ, ← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).2.2.1
  have hsh_p_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ≠ 0 := by
    intro τ hτ
    rw [hzp_eq τ, ← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).2.2.2
  -- First-derivative norm bound along both segments: ‖F'(z_±(τ))‖ ≤ 9 / s²
  have hFp_m : ∀ τ ∈ Icc (0 : ℝ) 1, ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)‖ ≤ 9 / s ^ 2 := by
    intro τ hτ
    rw [hzm_eq τ, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, norm_sq_sinh_half]
    have : 2 * (kernelN (s - τ * d) (y - τ * t) / 2) = kernelN (s - τ * d) (y - τ * t) := by ring
    rw [this]
    exact (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).1
  have hFp_p : ∀ τ ∈ Icc (0 : ℝ) 1, ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)‖ ≤ 9 / s ^ 2 := by
    intro τ hτ
    rw [hzp_eq τ, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, norm_sq_sinh_half]
    have : 2 * (kernelN (s + τ * d) (y - τ * t) / 2) = kernelN (s + τ * d) (y - τ * t) := by ring
    rw [this]
    exact (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).2.1
  -- Key identity: Wy = (F(z0) - F(z0 + wm)).re + (F(z0) - F(z0 + wp)).re
  have hWy_eq : Wy = (farCotH z0 - farCotH (z0 + wm)).re + (farCotH z0 - farCotH (z0 + wp)).re := by
    have h0 := (farCotH_re_im (v := y) (α := s) hN0_pos.ne').1
    have hm_N : kernelN (s - d) (y - t) = kernelDminus d t s y := by
      unfold kernelDminus kernelN; rw [← Real.cosh_neg, neg_sub]
    have hp_N : kernelN (s + d) (y - t) = kernelDplus d t s y := by
      unfold kernelDplus kernelN; rw [← Real.cosh_neg, neg_sub]
    have h1 := (farCotH_re_im (v := y - t) (α := s - d) (by rw [hm_N]; exact hNm_pos.ne')).1
    have h2 := (farCotH_re_im (v := y - t) (α := s + d) (by rw [hp_N]; exact hNp_pos.ne')).1
    have hz1 : z0 + wm = ((y - t : ℝ) : ℂ) + ((s - d : ℝ) : ℂ) * Complex.I := by
      simpa using hzm_eq 1
    have hz2 : z0 + wp = ((y - t : ℝ) : ℂ) + ((s + d : ℝ) : ℂ) * Complex.I := by
      simpa using hzp_eq 1
    rw [Complex.sub_re, Complex.sub_re, hz1, hz2, h0, h1, h2, hm_N, hp_N]
    have hsh_neg : Real.sinh (y - t) = -Real.sinh (t - y) := by rw [← Real.sinh_neg, neg_sub]
    rw [hsh_neg]
    dsimp only [Wy]; unfold kernelPairSlope; ring
  -- Bound 2: |Wy| ≤ 42 d / s² via MVT on farCotH along z0 + τ wm and z0 + τ wp
  have hWy_bound : |Wy| ≤ 42 * d / s ^ 2 := by
    have hdiff_m : ‖farCotH (z0 + wm) - farCotH z0‖ ≤ (9 / s ^ 2) * ‖wm‖ := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ : ℝ => farCotH (z0 + (τ : ℂ) * wm))
        (f' := fun τ : ℝ => (-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm)
        (s := Icc (0 : ℝ) 1) (C := (9 / s ^ 2) * ‖wm‖)
        (fun τ hτ => by
          have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wm) wm τ := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wm).const_add z0
          have hc := (farCotH_hasDerivAt (hsh_m_ne τ hτ)).scomp τ hl
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc.hasDerivWithinAt)
        (fun τ hτ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hFp_m τ hτ) (norm_nonneg _))
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa using hmv
    have hdiff_p : ‖farCotH (z0 + wp) - farCotH z0‖ ≤ (9 / s ^ 2) * ‖wp‖ := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ : ℝ => farCotH (z0 + (τ : ℂ) * wp))
        (f' := fun τ : ℝ => (-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp)
        (s := Icc (0 : ℝ) 1) (C := (9 / s ^ 2) * ‖wp‖)
        (fun τ hτ => by
          have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wp) wp τ := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wp).const_add z0
          have hc := (farCotH_hasDerivAt (hsh_p_ne τ hτ)).scomp τ hl
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc.hasDerivWithinAt)
        (fun τ hτ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hFp_p τ hτ) (norm_nonneg _))
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa using hmv
    have hm_re : |(farCotH z0 - farCotH (z0 + wm)).re| ≤ (9 / s ^ 2) * ((7 / 3 : ℝ) * d) := by
      calc |(farCotH z0 - farCotH (z0 + wm)).re|
          ≤ ‖farCotH z0 - farCotH (z0 + wm)‖ := Complex.abs_re_le_norm _
        _ = ‖farCotH (z0 + wm) - farCotH z0‖ := norm_sub_rev _ _
        _ ≤ (9 / s ^ 2) * ‖wm‖ := hdiff_m
        _ ≤ (9 / s ^ 2) * ((7 / 3 : ℝ) * d) := mul_le_mul_of_nonneg_left hwm_le (by positivity)
    have hp_re : |(farCotH z0 - farCotH (z0 + wp)).re| ≤ (9 / s ^ 2) * ((7 / 3 : ℝ) * d) := by
      calc |(farCotH z0 - farCotH (z0 + wp)).re|
          ≤ ‖farCotH z0 - farCotH (z0 + wp)‖ := Complex.abs_re_le_norm _
        _ = ‖farCotH (z0 + wp) - farCotH z0‖ := norm_sub_rev _ _
        _ ≤ (9 / s ^ 2) * ‖wp‖ := hdiff_p
        _ ≤ (9 / s ^ 2) * ((7 / 3 : ℝ) * d) := mul_le_mul_of_nonneg_left hwp_le (by positivity)
    rw [hWy_eq]
    have htri := abs_add_le (farCotH z0 - farCotH (z0 + wm)).re (farCotH z0 - farCotH (z0 + wp)).re
    have heq : (9 / s ^ 2) * ((7 / 3 : ℝ) * d) + (9 / s ^ 2) * ((7 / 3 : ℝ) * d) = 42 * d / s ^ 2 := by ring
    linarith
  -- Bound 1: |Wt| ≤ 6 + 6 / s
  have hWt_bound : |Wt| ≤ 6 + 6 / s := by
    -- Wt = 2 + L_v(y - t, s - d) + L_v(y - t, s + d), and |L_v(v, α)| ≤ 2 + 2/|α_red| ≤ 2 + 8/(3s) < 2 + 3/s!
    have hLv_bound : ∀ α : ℝ, (3 / 4 : ℝ) * s ≤ |α| → |α| ≤ Real.pi →
        |Real.sinh (y - t) / kernelN α (y - t)| ≤ 2 + 3 / s := by
      intro α hα_lo hα_hi
      have hα_pos : 0 < |α| := lt_of_lt_of_le (by positivity) hα_lo
      have hQ := periodicLogRem_deriv_abs_le_two (v := y - t) (α := α) (abs_pos.mp hα_pos) hα_hi
      have hden_pos : 0 < (y - t) ^ 2 + α ^ 2 := by
        have hαsq : 0 < α ^ 2 := by rw [← sq_abs α]; positivity
        linarith [sq_nonneg (y - t)]
      have hfrac : |2 * (y - t) / ((y - t) ^ 2 + α ^ 2)| ≤ 1 / |α| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hα_pos]
        have hsq := sq_nonneg (|y - t| - |α|)
        nlinarith only [hsq, sq_abs (y - t), sq_abs α]
      have hinv : 1 / |α| ≤ 3 / s := by
        rw [div_le_div_iff₀ hα_pos hs]; linarith
      have htri : |Real.sinh (y - t) / kernelN α (y - t)| ≤
          |Real.sinh (y - t) / kernelN α (y - t) - 2 * (y - t) / ((y - t) ^ 2 + α ^ 2)| +
          |2 * (y - t) / ((y - t) ^ 2 + α ^ 2)| := by
        have heq : Real.sinh (y - t) / kernelN α (y - t) =
            (Real.sinh (y - t) / kernelN α (y - t) - 2 * (y - t) / ((y - t) ^ 2 + α ^ 2)) +
            2 * (y - t) / ((y - t) ^ 2 + α ^ 2) := by ring
        conv_lhs => rw [heq]
        exact abs_add_le _ _
      linarith only [htri, hQ, hfrac, hinv]
    have hWt_eq : Wt = 2 + Real.sinh (y - t) / kernelN (s - d) (y - t) +
        Real.sinh (y - t) / kernelN (s + d) (y - t) := by
      dsimp only [Wt]; unfold kernelPairSlope kernelDminus kernelDplus kernelN
      have h1 : Real.sinh (t - y) = -Real.sinh (y - t) := by rw [← Real.sinh_neg, neg_sub]
      have h2 : Real.cosh (t - y) = Real.cosh (y - t) := by rw [← Real.cosh_neg, neg_sub]
      rw [h1, h2]; ring
    rw [hWt_eq]
    have hm_b : |Real.sinh (y - t) / kernelN (s - d) (y - t)| ≤ 2 + 3 / s :=
      hLv_bound (s - d) (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    have hp_b : |Real.sinh (y - t) / kernelN (s + d) (y - t)| ≤ 2 + 3 / s := by
      by_cases hsp : s + d ≤ Real.pi
      · exact hLv_bound (s + d) (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; exact hsp)
      · push_neg at hsp
        have hper : kernelN (s + d) (y - t) = kernelN (2 * Real.pi - (s + d)) (y - t) := by
          unfold kernelN; rw [Real.cos_two_pi_sub]
        rw [hper]
        exact hLv_bound (2 * Real.pi - (s + d)) (by rw [abs_of_pos (by linarith)]; linarith)
          (by rw [abs_of_pos (by linarith)]; linarith)
    have htri1 := abs_add_le (2 + Real.sinh (y - t) / kernelN (s - d) (y - t))
      (Real.sinh (y - t) / kernelN (s + d) (y - t))
    have htri2 := abs_add_le (2 : ℝ) (Real.sinh (y - t) / kernelN (s - d) (y - t))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    have h6 : 2 + (2 + 3 / s) + (2 + 3 / s) = 6 + 6 / s := by ring
    linarith only [htri1, htri2, hm_b, hp_b, h6]
  -- Bound 3: |Kt| ≤ 42 d / s² + 13 d + 9 d / s
  have hKt_bound : |Kt| ≤ 42 * d / s ^ 2 + 13 * d + 9 * d / s := by
    have hKt_eq : Kt = -Wy + 2 * (1 - Real.exp (-t)) * kernelU s y := by
      dsimp only [Kt, Wt, Wy]; unfold kernelU; ring
    rw [hKt_eq]
    have htri := abs_add_le (-Wy) (2 * (1 - Real.exp (-t)) * kernelU s y)
    rw [abs_neg] at htri
    have h1e_nn : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have h1e_le : 1 - Real.exp (-t) ≤ t := by
      have : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      linarith
    have hU_nn : 0 ≤ kernelU s y := by
      unfold kernelU; exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy0) hN0_pos.le)
    have hU_le : kernelU s y ≤ 3 + 2 / s := kernelU_le_three_add_two_div hs hsπ
    have hterm2 : |2 * (1 - Real.exp (-t)) * kernelU s y| ≤ 13 * d + 9 * d / s := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 2 * (1 - Real.exp (-t)) * kernelU s y ≤ 2 * ((21 / 10 : ℝ) * d) * (3 + 2 / s) :=
        mul_le_mul (by linarith only [h1e_le, ht_cone]) hU_le hU_nn (by positivity)
      have h2 : 2 * ((21 / 10 : ℝ) * d) * (3 + 2 / s) = (63 / 5) * d + (42 / 5) * (d / s) := by ring
      have h3 : 9 * d / s = 9 * (d / s) := by ring
      have hds_nn : 0 ≤ d / s := div_nonneg hd.le hs.le
      linarith only [h1, h2, h3, hd, hds_nn]
    linarith only [htri, hWy_bound, hterm2]
  -- Bound 4: |Ky| ≤ 552 d² / s³ + 23 d² / s²
  have hKy_bound : |Ky| ≤ 552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2 := by
    let Uy := (1 - Real.cosh y * Real.cos s) / kernelN s y ^ 2
    have hKy_eq : Ky = (Wy - 2 * t * Uy) + 2 * (t - correctionH t) * Uy := by
      dsimp only [Ky, Uy]; ring
    rw [hKy_eq]
    have htri := abs_add_le (Wy - 2 * t * Uy) (2 * (t - correctionH t) * Uy)
    -- Sub-bound 4b: |2 (t - correctionH t) Uy| ≤ 23 d² / s²
    have hsub4b : |2 * (t - correctionH t) * Uy| ≤ 23 * d ^ 2 / s ^ 2 := by
      have htc_nn : 0 ≤ t - correctionH t := by
        unfold correctionH; linarith [Real.add_one_le_exp (-t)]
      have htc_le : t - correctionH t ≤ t ^ 2 / 2 := by
        unfold correctionH
        -- exp(-t) ≤ 1 - t + t²/2 for t ≥ 0: derivative of (1 - t + t²/2 - exp(-t)) is -1 + t + exp(-t) ≥ 0
        have hmono : MonotoneOn (fun q : ℝ => 1 - q + q ^ 2 / 2 - Real.exp (-q)) (Ici 0) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          · exact (by fun_prop : Continuous fun q : ℝ => 1 - q + q ^ 2 / 2 - Real.exp (-q)).continuousOn
          · intro q _
            have hd1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (-1 + q + Real.exp (-q)) q := by
              have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
              have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) q q := by
                convert ((hasDerivAt_id q).pow 2).div_const (2 : ℝ) using 1; simp only [id]; ring
              have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-q)) q := by
                simpa using (Real.hasDerivAt_exp (-q)).comp q (hasDerivAt_id q).neg
              convert (h1.add h2).sub h3 using 1; ring
            exact hd1.hasDerivWithinAt
          · intro q _; linarith [Real.add_one_le_exp (-q)]
        have h0 := hmono (Set.left_mem_Ici : (0 : ℝ) ∈ Ici 0) ht0 ht0
        simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          add_zero, neg_zero, Real.exp_zero, sub_self] at h0
        linarith
      have hUy_le : |Uy| ≤ 5 / s ^ 2 := kernelUy_abs_le_five_div_sq hs hsπ
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg htc_nn]
      have h1 : 2 * (t - correctionH t) * |Uy| ≤ t ^ 2 * (5 / s ^ 2) :=
        mul_le_mul (by linarith) hUy_le (abs_nonneg _) (by positivity)
      have ht2 : t ^ 2 ≤ (441 / 100 : ℝ) * d ^ 2 := by
        have := pow_le_pow_left₀ ht0 ht_cone 2; nlinarith
      have h2 : t ^ 2 * (5 / s ^ 2) ≤ (441 / 100 : ℝ) * d ^ 2 * (5 / s ^ 2) :=
        mul_le_mul_of_nonneg_right ht2 (by positivity)
      have h3 : (441 / 100 : ℝ) * d ^ 2 * (5 / s ^ 2) ≤ 23 * d ^ 2 / s ^ 2 := by
        have ha : (441 / 100 : ℝ) * d ^ 2 * (5 / s ^ 2) = (2205 / 100) * (d ^ 2 / s ^ 2) := by ring
        have hb : 23 * d ^ 2 / s ^ 2 = 23 * (d ^ 2 / s ^ 2) := by ring
        have hnn : 0 ≤ d ^ 2 / s ^ 2 := by positivity
        linarith only [ha, hb, hnn]
      exact h1.trans (h2.trans h3)
    -- Sub-bound 4a: |Wy - 2 t Uy| ≤ 552 d² / s³ via taylor2_bound_unit on g_±(τ) = (F(z0 + τ w_±)).re
    have hsub4a : |Wy - 2 * t * Uy| ≤ 552 * d ^ 2 / s ^ 3 := by
      -- First check: (-1 / (2 * sinh(z0 / 2)²)).re = Uy!
      have hFp0_re : (-1 / (2 * Complex.sinh (z0 / 2) ^ 2)).re = Uy := by
        have hderiv0 : HasDerivAt (fun q : ℝ => (farCotH ((q : ℂ) + (s : ℂ) * Complex.I)).re)
            ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)).re) y := by
          have hl : HasDerivAt (fun q : ℝ => (q : ℂ) + (s : ℂ) * Complex.I) 1 y := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((s : ℂ) * Complex.I)
          have hc := (farCotH_hasDerivAt (by simpa using hsh_m_ne 0 ⟨le_rfl, zero_le_one⟩)).scomp y hl
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc
          simpa [Function.comp_def, Complex.reCLM_apply] using hre
        have hderiv_real : HasDerivAt (fun q : ℝ => Real.sinh q / kernelN s q) Uy y := by
          have h1 := Real.hasDerivAt_sinh y
          have h2 : HasDerivAt (fun q : ℝ => kernelN s q) (Real.sinh y) y :=
            (Real.hasDerivAt_cosh y).sub_const (Real.cos s)
          convert h1.div h2 hN0_pos.ne' using 1
          dsimp only [Uy]; congr 1; unfold kernelN
          have hsq : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := by linarith [Real.cosh_sq y]
          linarith [show Real.cosh y * (Real.cosh y - Real.cos s) - Real.sinh y * Real.sinh y =
            (Real.cosh y ^ 2 - Real.sinh y ^ 2) - Real.cosh y * Real.cos s by ring]
        have heq_fn : (fun q : ℝ => (farCotH ((q : ℂ) + (s : ℂ) * Complex.I)).re) =
            (fun q : ℝ => Real.sinh q / kernelN s q) := by
          ext q
          have hNq : kernelN s q ≠ 0 := (lt_of_lt_of_le (div_pos (sq_pos_of_pos hs) (by norm_num))
            (kernelN_ge_sq_div_five (by rw [abs_of_pos hs]; exact hsπ))).ne'
          exact (farCotH_re_im hNq).1
        rw [heq_fn] at hderiv0
        exact hderiv0.unique hderiv_real
      -- Note: ((-1 / (2 * sinh(z0/2)²)) * wm).re + ((-1 / (2 * sinh(z0/2)²)) * wp).re = -2 * t * Uy
      have hlin_sum : ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wm).re +
          ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wp).re = -(2 * t * Uy) := by
        have hadd : wm + wp = ((-2 * t : ℝ) : ℂ) := by dsimp only [wm, wp]; push_cast; ring
        have h1 : ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wm).re +
            ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wp).re =
            ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * (wm + wp)).re := by
          rw [← Complex.add_re, ← mul_add]
        rw [h1, hadd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hFp0_re]
        ring
      -- Apply taylor2_bound_unit to g_m(τ) = (F(z0 + τ wm)).re and g_p(τ) = (F(z0 + τ wp)).re
      have htm : |(farCotH (z0 + wm)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wm).re| ≤
          ((102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2)) / 2 := by
        have htb := taylor2_bound_unit (by positivity : (0 : ℝ) ≤ (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2))
          (g := fun τ : ℝ => (farCotH (z0 + (τ : ℂ) * wm)).re)
          (g' := fun τ : ℝ => ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm).re)
          (g'' := fun τ : ℝ => ((Complex.cosh ((z0 + (τ : ℂ) * wm) / 2) /
            (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3)) * wm ^ 2).re)
          (fun τ hτ => by
            have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wm) wm τ := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wm).const_add z0
            have hc := (farCotH_hasDerivAt (hsh_m_ne τ hτ)).scomp τ hl
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc
            simpa [Function.comp_def, smul_eq_mul, mul_comm, Complex.reCLM_apply] using hre)
          (fun τ hτ => by
            have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wm) wm τ := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wm).const_add z0
            have hc := ((farCotH_deriv_hasDerivAt (hsh_m_ne τ hτ)).scomp τ hl).mul_const wm
            have hc' : HasDerivAt (fun q : ℝ => (-1 / (2 * Complex.sinh ((z0 + (q : ℂ) * wm) / 2) ^ 2)) * wm)
                ((Complex.cosh ((z0 + (τ : ℂ) * wm) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3)) * wm ^ 2) τ := by
              convert hc using 1; simp only [smul_eq_mul]; ring
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc'
            simpa [Function.comp_def, Complex.reCLM_apply] using hre)
          (fun τ hτ => by
            have hsh_ne : 2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3 ≠ 0 :=
              mul_ne_zero two_ne_zero (pow_ne_zero 3 (hsh_m_ne τ hτ))
            have hc1 : ContinuousAt (fun q : ℝ => (z0 + (q : ℂ) * wm) / 2) τ := by fun_prop
            have hc2 : ContinuousAt (fun q : ℝ => Complex.cosh ((z0 + (q : ℂ) * wm) / 2) /
                (2 * Complex.sinh ((z0 + (q : ℂ) * wm) / 2) ^ 3) * wm ^ 2) τ :=
              (((Complex.continuous_cosh.continuousAt.comp hc1).div
                ((continuousAt_const.mul ((Complex.continuous_sinh.continuousAt.comp hc1).pow 3))) hsh_ne).mul
                continuousAt_const)
            exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt)
          (fun τ hτ => by
            calc |((Complex.cosh ((z0 + (τ : ℂ) * wm) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3)) * wm ^ 2).re|
                ≤ ‖(Complex.cosh ((z0 + (τ : ℂ) * wm) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3)) * wm ^ 2‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖Complex.cosh ((z0 + (τ : ℂ) * wm) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 3)‖ * ‖wm‖ ^ 2 := by
                  rw [norm_mul, norm_pow]
              _ ≤ (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2) := by
                  have h2d := farCotH_second_deriv_bound hs (hv_seg τ hτ)
                    (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).2.2.1
                  rw [hzm_eq τ]
                  exact mul_le_mul h2d (by rw [hwm_sq]; exact htd_sq) (sq_nonneg _) (by positivity))
        simpa using htb
      have htp : |(farCotH (z0 + wp)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wp).re| ≤
          ((102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2)) / 2 := by
        have htb := taylor2_bound_unit (by positivity : (0 : ℝ) ≤ (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2))
          (g := fun τ : ℝ => (farCotH (z0 + (τ : ℂ) * wp)).re)
          (g' := fun τ : ℝ => ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp).re)
          (g'' := fun τ : ℝ => ((Complex.cosh ((z0 + (τ : ℂ) * wp) / 2) /
            (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3)) * wp ^ 2).re)
          (fun τ hτ => by
            have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wp) wp τ := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wp).const_add z0
            have hc := (farCotH_hasDerivAt (hsh_p_ne τ hτ)).scomp τ hl
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc
            simpa [Function.comp_def, smul_eq_mul, mul_comm, Complex.reCLM_apply] using hre)
          (fun τ hτ => by
            have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wp) wp τ := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wp).const_add z0
            have hc := ((farCotH_deriv_hasDerivAt (hsh_p_ne τ hτ)).scomp τ hl).mul_const wp
            have hc' : HasDerivAt (fun q : ℝ => (-1 / (2 * Complex.sinh ((z0 + (q : ℂ) * wp) / 2) ^ 2)) * wp)
                ((Complex.cosh ((z0 + (τ : ℂ) * wp) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3)) * wp ^ 2) τ := by
              convert hc using 1; simp only [smul_eq_mul]; ring
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc'
            simpa [Function.comp_def, Complex.reCLM_apply] using hre)
          (fun τ hτ => by
            have hsh_ne : 2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3 ≠ 0 :=
              mul_ne_zero two_ne_zero (pow_ne_zero 3 (hsh_p_ne τ hτ))
            have hc1 : ContinuousAt (fun q : ℝ => (z0 + (q : ℂ) * wp) / 2) τ := by fun_prop
            have hc2 : ContinuousAt (fun q : ℝ => Complex.cosh ((z0 + (q : ℂ) * wp) / 2) /
                (2 * Complex.sinh ((z0 + (q : ℂ) * wp) / 2) ^ 3) * wp ^ 2) τ :=
              (((Complex.continuous_cosh.continuousAt.comp hc1).div
                ((continuousAt_const.mul ((Complex.continuous_sinh.continuousAt.comp hc1).pow 3))) hsh_ne).mul
                continuousAt_const)
            exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt)
          (fun τ hτ => by
            calc |((Complex.cosh ((z0 + (τ : ℂ) * wp) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3)) * wp ^ 2).re|
                ≤ ‖(Complex.cosh ((z0 + (τ : ℂ) * wp) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3)) * wp ^ 2‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖Complex.cosh ((z0 + (τ : ℂ) * wp) / 2) / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 3)‖ * ‖wp‖ ^ 2 := by
                  rw [norm_mul, norm_pow]
              _ ≤ (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2) := by
                  have h2d := farCotH_second_deriv_bound hs (hv_seg τ hτ)
                    (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y - τ * t)).2.2.2
                  rw [hzp_eq τ]
                  exact mul_le_mul h2d (by rw [hwp_sq]; exact htd_sq) (sq_nonneg _) (by positivity))
        simpa using htb
      have hcomb_eq : Wy - 2 * t * Uy =
          -(((farCotH (z0 + wm)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wm).re) +
            ((farCotH (z0 + wp)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wp).re)) := by
        rw [hWy_eq, Complex.sub_re, Complex.sub_re]
        linarith only [hlin_sum]
      rw [hcomb_eq, abs_neg]
      have htri2 := abs_add_le
        ((farCotH (z0 + wm)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wm).re)
        ((farCotH (z0 + wp)).re - (farCotH z0).re - ((-1 / (2 * Complex.sinh (z0 / 2) ^ 2)) * wp).re)
      have hnum : (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2) ≤ 552 * d ^ 2 / s ^ 3 := by
        have ha : (102 / s ^ 3) * ((541 / 100 : ℝ) * d ^ 2) = (55182 / 100) * (d ^ 2 / s ^ 3) := by ring
        have hb : 552 * d ^ 2 / s ^ 3 = 552 * (d ^ 2 / s ^ 3) := by ring
        have hnn : 0 ≤ d ^ 2 / s ^ 3 := by positivity
        linarith only [ha, hb, hnn]
      linarith only [htri2, htm, htp, hnum]
    linarith only [htri, hsub4a, hsub4b]
  exact ⟨hWt_bound, hWy_bound, hKt_bound, hKy_bound⟩

#print axioms norm_sq_sinh_half
#print axioms norm_cosh_half_le
#print axioms farCotH_re_im
#print axioms farCotH_hasDerivAt
#print axioms farCotH_deriv_hasDerivAt
#print axioms far_segment_kernelN_bound
#print axioms farCotH_second_deriv_bound
#print axioms far_kernel_deriv_bounds_wide
end VortexM2
