import VortexM2.FarKernelModulus

open Set MeasureTheory
namespace VortexM2

/-! # Far-source baseline, increment, and integral bounds (`thm:moduli` Step 3, wide-cone `m = 2`)

Combines `FarKernelModulus` (`far_kernel_deriv_bounds_wide`) with `FarModulusBounds`
(`far_inv_integral_le_endpointWeight`, `far_inv_sq_integral_le`, `far_modulus_wide_scalar_caps`)
to prove the four far-source (`4 d ≤ s ≤ π`) integral bounds:
- Far `ΔW` multiplier: `≤ 6 r`
- Far density multiplier: `≤ 10 r`
- Far `ΔK` source: `≤ (11 + 50) r`
- Far density source: `≤ 25 r`
(Total far-source boundary modulus `6 + 10 + 11 + 50 + 25 = 102 r`).
-/

/-- Far-source baseline bounds (`sec3_newton_modulus.tex` Step 3(b),(d)):
for `0 < d`, `4 d ≤ s ≤ π`, `0 ≤ t₀ ≤ 2 d`, `0 ≤ y₀ ≤ 16 / 5`:
- `|kernelW d t₀ s y₀ - 2 t₀ kernelU s y₀| ≤ 45 d² / s²`
- `|kernelW d t₀ s y₀| ≤ 12 d + 20 d / s`
- `|kernelCorrected d t₀ s y₀| ≤ d² (45 / s² + 12 + 8 / s)`. -/
theorem far_baseline_WK_bounds_wide {d s t₀ y₀ : ℝ}
    (hd : 0 < d) (hs4 : 4 * d ≤ s) (hsπ : s ≤ Real.pi)
    (ht0 : 0 ≤ t₀) (ht_cone : t₀ ≤ 2 * d)
    (hy0 : 0 ≤ y₀) (_hy_cap : y₀ ≤ 16 / 5) :
    |kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀| ≤ 45 * d ^ 2 / s ^ 2 ∧
    |kernelW d t₀ s y₀| ≤ 12 * d + 20 * d / s ∧
    |kernelCorrected d t₀ s y₀| ≤ d ^ 2 * (45 / s ^ 2 + 12 + 8 / s) := by
  have hs : 0 < s := by linarith
  have hN0_pos : 0 < kernelN s y₀ := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs) (by norm_num))
    (kernelN_ge_sq_div_five (by rw [abs_of_pos hs]; exact hsπ))
  let z0 : ℂ := (y₀ : ℂ) + (s : ℂ) * Complex.I
  let wm : ℂ := (-t₀ : ℝ) + (-d : ℝ) * Complex.I
  let wp : ℂ := (-t₀ : ℝ) + (d : ℝ) * Complex.I
  have hwm_sq : ‖wm‖ ^ 2 = t₀ ^ 2 + d ^ 2 := by
    dsimp only [wm]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hwp_sq : ‖wp‖ ^ 2 = t₀ ^ 2 + d ^ 2 := by
    dsimp only [wp]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have htd_sq : t₀ ^ 2 + d ^ 2 ≤ 5 * d ^ 2 := by
    have ht2 : t₀ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ ht0 ht_cone 2
    nlinarith
  have hzm_eq : ∀ τ : ℝ, z0 + (τ : ℂ) * wm = ((y₀ - τ * t₀ : ℝ) : ℂ) + ((s - τ * d : ℝ) : ℂ) * Complex.I := by
    intro τ; dsimp only [z0, wm]; push_cast; ring
  have hzp_eq : ∀ τ : ℝ, z0 + (τ : ℂ) * wp = ((y₀ - τ * t₀ : ℝ) : ℂ) + ((s + τ * d : ℝ) : ℂ) * Complex.I := by
    intro τ; dsimp only [z0, wp]; push_cast; ring
  have hN_seg_pos : ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < kernelN (s - τ * d) (y₀ - τ * t₀) ∧ 0 < kernelN (s + τ * d) (y₀ - τ * t₀) := by
    intro τ hτ
    have hseg := far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y₀ - τ * t₀)
    constructor
    · have h1 := norm_sq_sinh_half (y₀ - τ * t₀) (s - τ * d)
      have h2 := pow_le_pow_left₀ (by positivity) hseg.2.2.1 2
      have h3 : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
      linarith
    · have h1 := norm_sq_sinh_half (y₀ - τ * t₀) (s + τ * d)
      have h2 := pow_le_pow_left₀ (by positivity) hseg.2.2.2 2
      have h3 : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
      linarith
  have hsh_m_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ≠ 0 := by
    intro τ hτ; rw [hzm_eq τ, ← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y₀ - τ * t₀)).2.2.1
  have hsh_p_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ≠ 0 := by
    intro τ hτ; rw [hzp_eq τ, ← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y₀ - τ * t₀)).2.2.2
  -- First-derivative identity for τ ↦ log N(s ± τ d, y₀ - τ t₀) = (farCotH(z0 + τ w_±) * w_±).re
  have hlog_deriv_m : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun q : ℝ => Real.log (kernelN (s - q * d) (y₀ - q * t₀)))
        ((farCotH (z0 + (τ : ℂ) * wm) * wm).re) τ := by
    intro τ hτ
    have hNpos := (hN_seg_pos τ hτ).1
    have h1 : HasDerivAt (fun q : ℝ => Real.cosh (y₀ - q * t₀))
        (Real.sinh (y₀ - τ * t₀) * (-t₀)) τ := by
      have hl : HasDerivAt (fun q : ℝ => y₀ - q * t₀) (-t₀) τ := by
        simpa using ((hasDerivAt_id τ).mul_const t₀).const_sub y₀
      exact (Real.hasDerivAt_cosh _).comp τ hl
    have h2 : HasDerivAt (fun q : ℝ => Real.cos (s - q * d))
        (-Real.sin (s - τ * d) * (-d)) τ := by
      have hl : HasDerivAt (fun q : ℝ => s - q * d) (-d) τ := by
        simpa using ((hasDerivAt_id τ).mul_const d).const_sub s
      exact (Real.hasDerivAt_cos _).comp τ hl
    have hlog := (h1.sub h2).log hNpos.ne'
    convert hlog using 1
    rw [hzm_eq τ, Complex.mul_re]
    obtain ⟨hre, him⟩ := farCotH_re_im (v := y₀ - τ * t₀) (α := s - τ * d) hNpos.ne'
    rw [hre, him]
    have hwm_re : wm.re = -t₀ := by dsimp only [wm]; simp
    have hwm_im : wm.im = -d := by dsimp only [wm]; simp
    rw [hwm_re, hwm_im]; dsimp only [kernelN]; ring
  have hlog_deriv_p : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun q : ℝ => Real.log (kernelN (s + q * d) (y₀ - q * t₀)))
        ((farCotH (z0 + (τ : ℂ) * wp) * wp).re) τ := by
    intro τ hτ
    have hNpos := (hN_seg_pos τ hτ).2
    have h1 : HasDerivAt (fun q : ℝ => Real.cosh (y₀ - q * t₀))
        (Real.sinh (y₀ - τ * t₀) * (-t₀)) τ := by
      have hl : HasDerivAt (fun q : ℝ => y₀ - q * t₀) (-t₀) τ := by
        simpa using ((hasDerivAt_id τ).mul_const t₀).const_sub y₀
      exact (Real.hasDerivAt_cosh _).comp τ hl
    have h2 : HasDerivAt (fun q : ℝ => Real.cos (s + q * d))
        (-Real.sin (s + τ * d) * d) τ := by
      have hl : HasDerivAt (fun q : ℝ => s + q * d) d τ := by
        simpa using ((hasDerivAt_id τ).mul_const d).const_add s
      exact (Real.hasDerivAt_cos _).comp τ hl
    have hlog := (h1.sub h2).log hNpos.ne'
    convert hlog using 1
    rw [hzp_eq τ, Complex.mul_re]
    obtain ⟨hre, him⟩ := farCotH_re_im (v := y₀ - τ * t₀) (α := s + τ * d) hNpos.ne'
    rw [hre, him]
    have hwp_re : wp.re = -t₀ := by dsimp only [wp]; simp
    have hwp_im : wp.im = d := by dsimp only [wp]; simp
    rw [hwp_re, hwp_im]; dsimp only [kernelN]; ring
  -- Apply taylor2_bound_unit to log N(s ± τ d, y₀ - τ t₀)
  have htm : |Real.log (kernelN (s - d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wm).re| ≤
      (45 * d ^ 2 / s ^ 2) / 2 := by
    have htb := taylor2_bound_unit (by positivity : (0 : ℝ) ≤ 45 * d ^ 2 / s ^ 2)
      (g := fun τ : ℝ => Real.log (kernelN (s - τ * d) (y₀ - τ * t₀)))
      (g' := fun τ : ℝ => (farCotH (z0 + (τ : ℂ) * wm) * wm).re)
      (g'' := fun τ : ℝ => ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm ^ 2).re)
      hlog_deriv_m
      (fun τ hτ => by
        have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wm) wm τ := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wm).const_add z0
        have hc := ((farCotH_hasDerivAt (hsh_m_ne τ hτ)).scomp τ hl).mul_const wm
        have hc' : HasDerivAt (fun q : ℝ => farCotH (z0 + (q : ℂ) * wm) * wm)
            ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm ^ 2) τ := by
          convert hc using 1; simp only [smul_eq_mul]; ring
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc'
        simpa [Function.comp_def, Complex.reCLM_apply] using hre)
      (fun τ hτ => by
        have hsh_ne : 2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2 ≠ 0 :=
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hsh_m_ne τ hτ))
        have hc1 : ContinuousAt (fun q : ℝ => (z0 + (q : ℂ) * wm) / 2) τ := by fun_prop
        have hc2 : ContinuousAt (fun q : ℝ => -1 / (2 * Complex.sinh ((z0 + (q : ℂ) * wm) / 2) ^ 2) * wm ^ 2) τ :=
          ((continuousAt_const.div (continuousAt_const.mul ((Complex.continuous_sinh.continuousAt.comp hc1).pow 2))
            hsh_ne).mul continuousAt_const)
        exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt)
      (fun τ hτ => by
        calc |((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm ^ 2).re|
            ≤ ‖(-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)) * wm ^ 2‖ := Complex.abs_re_le_norm _
          _ = ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)‖ * ‖wm‖ ^ 2 := by rw [norm_mul, norm_pow]
          _ ≤ (9 / s ^ 2) * (5 * d ^ 2) := by
              have hFp : ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wm) / 2) ^ 2)‖ ≤ 9 / s ^ 2 := by
                rw [hzm_eq τ, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, norm_sq_sinh_half,
                  show 2 * (kernelN (s - τ * d) (y₀ - τ * t₀) / 2) = kernelN (s - τ * d) (y₀ - τ * t₀) by ring]
                exact (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y₀ - τ * t₀)).1
              exact mul_le_mul hFp (by rw [hwm_sq]; exact htd_sq) (sq_nonneg _) (by positivity)
          _ = 45 * d ^ 2 / s ^ 2 := by ring)
    simpa using htb
  have htp : |Real.log (kernelN (s + d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wp).re| ≤
      (45 * d ^ 2 / s ^ 2) / 2 := by
    have htb := taylor2_bound_unit (by positivity : (0 : ℝ) ≤ 45 * d ^ 2 / s ^ 2)
      (g := fun τ : ℝ => Real.log (kernelN (s + τ * d) (y₀ - τ * t₀)))
      (g' := fun τ : ℝ => (farCotH (z0 + (τ : ℂ) * wp) * wp).re)
      (g'' := fun τ : ℝ => ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp ^ 2).re)
      hlog_deriv_p
      (fun τ hτ => by
        have hl : HasDerivAt (fun q : ℝ => z0 + (q : ℂ) * wp) wp τ := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const wp).const_add z0
        have hc := ((farCotH_hasDerivAt (hsh_p_ne τ hτ)).scomp τ hl).mul_const wp
        have hc' : HasDerivAt (fun q : ℝ => farCotH (z0 + (q : ℂ) * wp) * wp)
            ((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp ^ 2) τ := by
          convert hc using 1; simp only [smul_eq_mul]; ring
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hc'
        simpa [Function.comp_def, Complex.reCLM_apply] using hre)
      (fun τ hτ => by
        have hsh_ne : 2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2 ≠ 0 :=
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hsh_p_ne τ hτ))
        have hc1 : ContinuousAt (fun q : ℝ => (z0 + (q : ℂ) * wp) / 2) τ := by fun_prop
        have hc2 : ContinuousAt (fun q : ℝ => -1 / (2 * Complex.sinh ((z0 + (q : ℂ) * wp) / 2) ^ 2) * wp ^ 2) τ :=
          ((continuousAt_const.div (continuousAt_const.mul ((Complex.continuous_sinh.continuousAt.comp hc1).pow 2))
            hsh_ne).mul continuousAt_const)
        exact (Complex.continuous_re.continuousAt.comp hc2).continuousWithinAt)
      (fun τ hτ => by
        calc |((-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp ^ 2).re|
            ≤ ‖(-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)) * wp ^ 2‖ := Complex.abs_re_le_norm _
          _ = ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)‖ * ‖wp‖ ^ 2 := by rw [norm_mul, norm_pow]
          _ ≤ (9 / s ^ 2) * (5 * d ^ 2) := by
              have hFp : ‖-1 / (2 * Complex.sinh ((z0 + (τ : ℂ) * wp) / 2) ^ 2)‖ ≤ 9 / s ^ 2 := by
                rw [hzp_eq τ, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, norm_sq_sinh_half,
                  show 2 * (kernelN (s + τ * d) (y₀ - τ * t₀) / 2) = kernelN (s + τ * d) (y₀ - τ * t₀) by ring]
                exact (far_segment_kernelN_bound hd hs4 hsπ hτ.1 hτ.2 (v := y₀ - τ * t₀)).2.1
              exact mul_le_mul hFp (by rw [hwp_sq]; exact htd_sq) (sq_nonneg _) (by positivity)
          _ = 45 * d ^ 2 / s ^ 2 := by ring)
    simpa using htb
  -- Combine: (farCotH z0 * wm).re + (farCotH z0 * wp).re = -2 t₀ * sinh y₀ / N(s, y₀)
  have hlin : (farCotH z0 * wm).re + (farCotH z0 * wp).re = -(2 * t₀ * (Real.sinh y₀ / kernelN s y₀)) := by
    have hadd : wm + wp = ((-2 * t₀ : ℝ) : ℂ) := by dsimp only [wm, wp]; push_cast; ring
    rw [← Complex.add_re, ← mul_add, hadd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, (farCotH_re_im hN0_pos.ne').1]
    ring
  have hDm_eq : kernelDminus d t₀ s y₀ = kernelN (s - d) (y₀ - t₀) := by
    unfold kernelDminus kernelN; rw [← Real.cosh_neg, neg_sub]
  have hDp_eq : kernelDplus d t₀ s y₀ = kernelN (s + d) (y₀ - t₀) := by
    unfold kernelDplus kernelN; rw [← Real.cosh_neg, neg_sub]
  have hW_rem : |kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀| ≤ 45 * d ^ 2 / s ^ 2 := by
    have heq : kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀ =
        -((Real.log (kernelN (s - d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wm).re) +
          (Real.log (kernelN (s + d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wp).re)) := by
      unfold kernelW kernelU
      rw [hDm_eq, hDp_eq]
      linarith only [hlin]
    rw [heq, abs_neg]
    have htri := abs_add_le
      (Real.log (kernelN (s - d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wm).re)
      (Real.log (kernelN (s + d) (y₀ - t₀)) - Real.log (kernelN s y₀) - (farCotH z0 * wp).re)
    linarith only [htri, htm, htp]
  have hU_nn : 0 ≤ kernelU s y₀ := by
    unfold kernelU; exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy0) hN0_pos.le)
  have hU_le : kernelU s y₀ ≤ 3 + 2 / s := kernelU_le_three_add_two_div hs hsπ
  -- Part 2: |W₀| ≤ 12 d + 20 d / s
  have hW0_bound : |kernelW d t₀ s y₀| ≤ 12 * d + 20 * d / s := by
    have htri : |kernelW d t₀ s y₀| ≤ |kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀| + |2 * t₀ * kernelU s y₀| := by
      have heq : kernelW d t₀ s y₀ = (kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀) + 2 * t₀ * kernelU s y₀ := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    have h2tU : |2 * t₀ * kernelU s y₀| ≤ 12 * d + 8 * d / s := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 2 * t₀ * kernelU s y₀ ≤ 2 * (2 * d) * (3 + 2 / s) :=
        mul_le_mul (by linarith) hU_le hU_nn (by positivity)
      linarith only [h1, show 2 * (2 * d) * (3 + 2 / s) = 12 * d + 8 * d / s by ring]
    have hds : 45 * d ^ 2 / s ^ 2 ≤ 12 * d / s := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs) hs]
      have h45 : 45 * d ≤ 12 * s := by linarith
      have hds_pos : 0 < d * s := mul_pos hd hs
      nlinarith
    have hsum : 12 * d + 8 * d / s + 12 * d / s = 12 * d + 20 * d / s := by ring
    linarith only [htri, hW_rem, h2tU, hds, hsum]
  -- Part 3: |K₀| ≤ d² (45 / s² + 12 + 8 / s)
  have hK0_bound : |kernelCorrected d t₀ s y₀| ≤ d ^ 2 * (45 / s ^ 2 + 12 + 8 / s) := by
    have hK_eq : kernelCorrected d t₀ s y₀ =
        (kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀) + 2 * (t₀ - correctionH t₀) * kernelU s y₀ := by
      unfold kernelCorrected; ring
    rw [hK_eq]
    have htri := abs_add_le (kernelW d t₀ s y₀ - 2 * t₀ * kernelU s y₀) (2 * (t₀ - correctionH t₀) * kernelU s y₀)
    have htc_nn : 0 ≤ t₀ - correctionH t₀ := by unfold correctionH; linarith [Real.add_one_le_exp (-t₀)]
    have htc_le : t₀ - correctionH t₀ ≤ t₀ ^ 2 / 2 := by
      unfold correctionH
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
    have hcomp : |2 * (t₀ - correctionH t₀) * kernelU s y₀| ≤ 4 * d ^ 2 * (3 + 2 / s) := by
      rw [abs_of_nonneg (by positivity)]
      have ht2 : t₀ ^ 2 ≤ 4 * d ^ 2 := by have := pow_le_pow_left₀ ht0 ht_cone 2; nlinarith
      exact mul_le_mul (by linarith) hU_le hU_nn (by positivity)
    have hring : 45 * d ^ 2 / s ^ 2 + 4 * d ^ 2 * (3 + 2 / s) = d ^ 2 * (45 / s ^ 2 + 12 + 8 / s) := by ring
    linarith only [htri, hW_rem, hcomp, hring]
  exact ⟨hW_rem, hW0_bound, hK0_bound⟩

/-- Far-source pointwise increment bounds via MVT along `τ ↦ (t_τ, y_τ)` (`sec3_newton_modulus.tex` Step 3(a),(c)):
- `|kernelW d t₁ s y₁ - kernelW d t₀ s y₀| ≤ r d (6 + 48 / s)`
- `|kernelCorrected d t₁ s y₁ - kernelCorrected d t₀ s y₀| ≤ r d (42 d / s² + 13 d + 9 d / s) + r s (552 d² / s³ + 23 d² / s²)`. -/
theorem far_deltaWK_bounds_wide {d s t₀ t₁ y₀ y₁ r : ℝ}
    (hd : 0 < d) (hs4 : 4 * d ≤ s) (hsπ : s ≤ Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (ht0_nn : 0 ≤ t₀) (ht0_cone : t₀ ≤ 2 * d) (ht1_nn : 0 ≤ t₁)
    (hy0_nn : 0 ≤ y₀) (hy0_cap : y₀ ≤ 16 / 5) (hy1_nn : 0 ≤ y₁)
    (hdt : |t₁ - t₀| ≤ r * d) (hdy : |y₁ - y₀| ≤ r * s) :
    |kernelW d t₁ s y₁ - kernelW d t₀ s y₀| ≤ r * d * (6 + 48 / s) ∧
    |kernelCorrected d t₁ s y₁ - kernelCorrected d t₀ s y₀| ≤
      r * d * (42 * d / s ^ 2 + 13 * d + 9 * d / s) +
      r * s * (552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2) := by
  have hs : 0 < s := by linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht1_cone : t₁ ≤ (21 / 10 : ℝ) * d := by
    have := (abs_le.mp hdt).2; nlinarith
  have hy1_cap : y₁ ≤ 33 / 10 := by
    have := (abs_le.mp hdy).2; nlinarith
  -- Segment points t_τ = t₀ + τ(t₁ - t₀), y_τ = y₀ + τ(y₁ - y₀)
  let tτ : ℝ → ℝ := fun τ => t₀ + τ * (t₁ - t₀)
  let yτ : ℝ → ℝ := fun τ => y₀ + τ * (y₁ - y₀)
  have hseg_bounds : ∀ τ ∈ Icc (0 : ℝ) 1,
      0 ≤ tτ τ ∧ tτ τ ≤ (21 / 10 : ℝ) * d ∧ 0 ≤ yτ τ ∧ yτ τ ≤ 33 / 10 := by
    intro τ hτ
    dsimp only [tτ, yτ]
    have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
    refine ⟨by nlinarith [hτ.1], by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1], by nlinarith [hτ.1, hτ.2]⟩
  have hN_ne : ∀ τ ∈ Icc (0 : ℝ) 1,
      kernelN s (yτ τ) ≠ 0 ∧ kernelDminus d (tτ τ) s (yτ τ) ≠ 0 ∧ kernelDplus d (tτ τ) s (yτ τ) ≠ 0 := by
    intro τ hτ
    have hN0 : 0 < kernelN s (yτ τ) := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs) (by norm_num))
      (kernelN_ge_sq_div_five (by rw [abs_of_pos hs]; exact hsπ))
    have hseg := far_segment_kernelN_bound hd hs4 hsπ zero_le_one le_rfl (v := yτ τ - tτ τ)
    have hNm : 0 < kernelDminus d (tτ τ) s (yτ τ) := by
      change 0 < kernelN (s - d) (tτ τ - yτ τ)
      rw [show kernelN (s - d) (tτ τ - yτ τ) = kernelN (s - 1 * d) (yτ τ - tτ τ) by
        unfold kernelN; rw [one_mul, ← Real.cosh_neg, neg_sub]]
      have h1 := norm_sq_sinh_half (yτ τ - tτ τ) (s - 1 * d)
      have h2 := pow_le_pow_left₀ (by positivity) hseg.2.2.1 2
      have h3 : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
      linarith
    have hNp : 0 < kernelDplus d (tτ τ) s (yτ τ) := by
      change 0 < kernelN (s + d) (tτ τ - yτ τ)
      rw [show kernelN (s + d) (tτ τ - yτ τ) = kernelN (s + 1 * d) (yτ τ - tτ τ) by
        unfold kernelN; rw [one_mul, ← Real.cosh_neg, neg_sub]]
      have h1 := norm_sq_sinh_half (yτ τ - tτ τ) (s + 1 * d)
      have h2 := pow_le_pow_left₀ (by positivity) hseg.2.2.2 2
      have h3 : 0 < ((3 * s) / (4 * Real.pi)) ^ 2 := by positivity
      linarith
    exact ⟨hN0.ne', hNm.ne', hNp.ne'⟩
  -- Chain-rule derivative of τ ↦ kernelW d (tτ τ) s (yτ τ)
  have hW_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun q => kernelW d (tτ q) s (yτ q))
        ((2 - kernelPairSlope d (tτ τ) s (yτ τ)) * (t₁ - t₀) +
         (2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) * (y₁ - y₀)) τ := by
    intro τ hτ
    obtain ⟨hN, hNm, hNp⟩ := hN_ne τ hτ
    have ht_d : HasDerivAt tτ (t₁ - t₀) τ := by simpa [tτ] using ((hasDerivAt_id τ).mul_const (t₁ - t₀)).const_add t₀
    have hy_d : HasDerivAt yτ (y₁ - y₀) τ := by simpa [yτ] using ((hasDerivAt_id τ).mul_const (y₁ - y₀)).const_add y₀
    have hty_d : HasDerivAt (fun q => tτ q - yτ q) ((t₁ - t₀) - (y₁ - y₀)) τ := ht_d.sub hy_d
    have hNs : HasDerivAt (fun q => kernelN s (yτ q)) (Real.sinh (yτ τ) * (y₁ - y₀)) τ := by
      simpa [kernelN] using ((Real.hasDerivAt_cosh (yτ τ)).comp τ hy_d).sub_const (Real.cos s)
    have hDm : HasDerivAt (fun q => kernelDminus d (tτ q) s (yτ q))
        (Real.sinh (tτ τ - yτ τ) * ((t₁ - t₀) - (y₁ - y₀))) τ := by
      simpa [kernelDminus, kernelN] using ((Real.hasDerivAt_cosh (tτ τ - yτ τ)).comp τ hty_d).sub_const (Real.cos (s - d))
    have hDp : HasDerivAt (fun q => kernelDplus d (tτ q) s (yτ q))
        (Real.sinh (tτ τ - yτ τ) * ((t₁ - t₀) - (y₁ - y₀))) τ := by
      simpa [kernelDplus, kernelN] using ((Real.hasDerivAt_cosh (tτ τ - yτ τ)).comp τ hty_d).sub_const (Real.cos (s + d))
    have htot := (((ht_d.const_mul 2).add ((hNs.log hN).const_mul 2)).sub (hDm.log hNm)).sub (hDp.log hNp)
    convert htot using 1
    unfold kernelPairSlope; ring
  -- Part 1: |W₁ - W₀| ≤ r d (6 + 48 / s)
  have hΔW : |kernelW d t₁ s y₁ - kernelW d t₀ s y₀| ≤ r * d * (6 + 48 / s) := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => kernelW d (tτ q) s (yτ q))
      (f' := fun τ => (2 - kernelPairSlope d (tτ τ) s (yτ τ)) * (t₁ - t₀) +
        (2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) * (y₁ - y₀))
      (s := Icc (0 : ℝ) 1) (C := r * d * (6 + 48 / s))
      (fun τ hτ => (hW_deriv τ hτ).hasDerivWithinAt)
      (fun τ hτ => by
        obtain ⟨ht0', ht1', hy0', hy1'⟩ := hseg_bounds τ hτ
        obtain ⟨hWt, hWy, _, _⟩ := far_kernel_deriv_bounds_wide hd hs4 hsπ ht0' ht1' hy0' hy1'
        rw [Real.norm_eq_abs]
        have htri := abs_add_le
          ((2 - kernelPairSlope d (tτ τ) s (yτ τ)) * (t₁ - t₀))
          ((2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) * (y₁ - y₀))
        rw [abs_mul, abs_mul] at htri
        have h1 : |2 - kernelPairSlope d (tτ τ) s (yτ τ)| * |t₁ - t₀| ≤ (6 + 6 / s) * (r * d) :=
          mul_le_mul hWt hdt (abs_nonneg _) (by positivity)
        have h2 : |2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)| * |y₁ - y₀| ≤
            (42 * d / s ^ 2) * (r * s) :=
          mul_le_mul hWy hdy (abs_nonneg _) (by positivity)
        have heq : (6 + 6 / s) * (r * d) + (42 * d / s ^ 2) * (r * s) = r * d * (6 + 48 / s) := by
          field_simp [hs.ne']; ring
        linarith only [htri, h1, h2, heq])
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [tτ, yτ, Real.norm_eq_abs] using hmv
  -- Part 2: |K₁ - K₀| ≤ r d (42 d / s² + 13 d + 9 d / s) + r s (552 d² / s³ + 23 d² / s²)
  have hΔK : |kernelCorrected d t₁ s y₁ - kernelCorrected d t₀ s y₀| ≤
      r * d * (42 * d / s ^ 2 + 13 * d + 9 * d / s) +
      r * s * (552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2) := by
    have hK_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun q => kernelCorrected d (tτ q) s (yτ q))
          (((2 - kernelPairSlope d (tτ τ) s (yτ τ)) - 2 * Real.exp (-(tτ τ)) * kernelU s (yτ τ)) * (t₁ - t₀) +
           ((2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) -
             2 * correctionH (tτ τ) * ((1 - Real.cosh (yτ τ) * Real.cos s) / kernelN s (yτ τ) ^ 2)) * (y₁ - y₀)) τ := by
      intro τ hτ
      obtain ⟨hN, _, _⟩ := hN_ne τ hτ
      have ht_d : HasDerivAt tτ (t₁ - t₀) τ := by simpa [tτ] using ((hasDerivAt_id τ).mul_const (t₁ - t₀)).const_add t₀
      have hy_d : HasDerivAt yτ (y₁ - y₀) τ := by simpa [yτ] using ((hasDerivAt_id τ).mul_const (y₁ - y₀)).const_add y₀
      have hh_d : HasDerivAt (fun q => correctionH (tτ q)) (Real.exp (-(tτ τ)) * (t₁ - t₀)) τ :=
        (correctionH_deriv (tτ τ)).comp τ ht_d
      have hU_d : HasDerivAt (fun q => kernelU s (yτ q))
          (((1 - Real.cosh (yτ τ) * Real.cos s) / kernelN s (yτ τ) ^ 2) * (y₁ - y₀)) τ := by
        have h1 : HasDerivAt (fun q => Real.sinh (yτ q)) (Real.cosh (yτ τ) * (y₁ - y₀)) τ :=
          (Real.hasDerivAt_sinh (yτ τ)).comp τ hy_d
        have h2 : HasDerivAt (fun q => kernelN s (yτ q)) (Real.sinh (yτ τ) * (y₁ - y₀)) τ := by
          simpa [kernelN] using ((Real.hasDerivAt_cosh (yτ τ)).comp τ hy_d).sub_const (Real.cos s)
        have hdiv := (h1.div h2 hN).const_add (1 : ℝ)
        convert hdiv using 1
        have hsq : Real.cosh (yτ τ) ^ 2 - Real.sinh (yτ τ) ^ 2 = 1 := by linarith [Real.cosh_sq (yτ τ)]
        have hN' : Real.cosh (yτ τ) - Real.cos s ≠ 0 := hN
        unfold kernelN
        field_simp [hN']
        linear_combination -(y₁ - y₀) * hsq
      have hprod := (hh_d.const_mul 2).mul hU_d
      have htot := (hW_deriv τ hτ).sub hprod
      convert htot using 1
      ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => kernelCorrected d (tτ q) s (yτ q))
      (f' := fun τ =>
        ((2 - kernelPairSlope d (tτ τ) s (yτ τ)) - 2 * Real.exp (-(tτ τ)) * kernelU s (yτ τ)) * (t₁ - t₀) +
        ((2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) -
          2 * correctionH (tτ τ) * ((1 - Real.cosh (yτ τ) * Real.cos s) / kernelN s (yτ τ) ^ 2)) * (y₁ - y₀))
      (s := Icc (0 : ℝ) 1)
      (C := r * d * (42 * d / s ^ 2 + 13 * d + 9 * d / s) + r * s * (552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2))
      (fun τ hτ => (hK_deriv τ hτ).hasDerivWithinAt)
      (fun τ hτ => by
        obtain ⟨ht0', ht1', hy0', hy1'⟩ := hseg_bounds τ hτ
        obtain ⟨_, _, hKt, hKy⟩ := far_kernel_deriv_bounds_wide hd hs4 hsπ ht0' ht1' hy0' hy1'
        rw [Real.norm_eq_abs]
        have htri := abs_add_le
          (((2 - kernelPairSlope d (tτ τ) s (yτ τ)) - 2 * Real.exp (-(tτ τ)) * kernelU s (yτ τ)) * (t₁ - t₀))
          (((2 * Real.sinh (yτ τ) / kernelN s (yτ τ) + kernelPairSlope d (tτ τ) s (yτ τ)) -
            2 * correctionH (tτ τ) * ((1 - Real.cosh (yτ τ) * Real.cos s) / kernelN s (yτ τ) ^ 2)) * (y₁ - y₀))
        rw [abs_mul, abs_mul] at htri
        have h1 := mul_le_mul hKt hdt (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hKy hdy (abs_nonneg _) (by positivity)
        linarith only [htri, h1, h2])
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [tτ, yτ, Real.norm_eq_abs] using hmv
  exact ⟨hΔW, hΔK⟩

/-- Complete far-source (`4 d ≤ s ≤ π`, `0 < d ≤ π / 4`) integral bounds for wide-cone `thm:moduli` (Step 3):
- Far `ΔW` multiplier: `≤ 6 r`
- Far density multiplier: `≤ 10 r`
- Far `ΔK` source: `≤ (11 + 50) r`
- Far density source: `≤ 25 r`. -/
theorem far_boundary_integrals_wide {G₀ G₁ : ℝ → ℝ} {d r : ℝ}
    (hG₀ : Measurable G₀) (hG₁ : Measurable G₁)
    (hd : 0 < d) (hd4 : 4 * d ≤ Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (h0_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₀ s)
    (h0_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 2 * s)
    (h0_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 16 / 5)
    (h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s)
    (hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ r * s) :
    let L := endpointWeight d
    (1 / (4 * Real.pi * d * L)) *
      (∫ s in (4 * d)..Real.pi, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
      6 * r ∧
    (1 / (4 * Real.pi * d * L)) *
      (∫ s in (4 * d)..Real.pi, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
      10 * r ∧
    (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (4 * d)..Real.pi, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      (11 + 50) * r ∧
    (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (4 * d)..Real.pi, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      25 * r := by
  intro L
  have hdπ : d ≤ Real.pi := by linarith
  have hL : 1 ≤ L := endpointWeight_ge_one ⟨d, hd.le, hdπ⟩ hd
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hd_mem : d ∈ Ioc (0 : ℝ) Real.pi := ⟨hd, hdπ⟩
  have hdt : |G₁ d - G₀ d| ≤ r * d := hdiff d hd_mem
  have ht0_nn : 0 ≤ G₀ d := h0_nn d hd_mem
  have ht0_cone : G₀ d ≤ 2 * d := h0_cone d hd_mem
  have ht0_cap : G₀ d ≤ 16 / 5 := h0_cap d hd_mem
  have ht1_nn : 0 ≤ G₁ d := h1_nn d hd_mem
  have hinv_le : (∫ s in (4 * d)..Real.pi, s⁻¹) ≤ L := far_inv_integral_le_endpointWeight hd
  have hinv_int : IntervalIntegrable (fun s : ℝ => s⁻¹) volume (4 * d) Real.pi := by
    apply ContinuousOn.intervalIntegrable_of_Icc hd4
    intro s hs; exact (continuousAt_inv₀ (by linarith [hs.1] : s ≠ 0)).continuousWithinAt
  have hconst_le : (∫ _ in (4 * d)..Real.pi, (1 : ℝ)) ≤ Real.pi := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith
  have hid_le : (∫ s in (4 * d)..Real.pi, s) ≤ Real.pi ^ 2 / 2 := by
    rw [integral_id]; nlinarith [sq_nonneg (4 * d)]
  have hsq_le : (∫ s in (4 * d)..Real.pi, s ^ 2) ≤ Real.pi ^ 3 / 3 := by
    rw [integral_pow]
    have h43 : 0 ≤ (4 * d) ^ 3 := by positivity
    norm_num
    linarith
  have hconst_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (4 * d) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hid_int : IntervalIntegrable (fun s : ℝ => s) volume (4 * d) Real.pi :=
    continuous_id.intervalIntegrable _ _
  have hsq_int : IntervalIntegrable (fun s : ℝ => s ^ 2) volume (4 * d) Real.pi :=
    (continuous_pow 2).intervalIntegrable _ _
  obtain ⟨hc1, hc2, hc3, hc4, hc5, _, _, _⟩ := far_modulus_wide_scalar_caps hd hd4
  have hmW0 : Measurable (fun s => kernelW d (G₀ d) s (G₀ s)) := measurable_kernelW_phase d (G₀ d) hG₀
  have hmW1 : Measurable (fun s => kernelW d (G₁ d) s (G₁ s)) := measurable_kernelW_phase d (G₁ d) hG₁
  have hmK0 : Measurable (fun s => kernelCorrected d (G₀ d) s (G₀ s)) := measurable_corrected_phase d (G₀ d) hG₀
  have hmK1 : Measurable (fun s => kernelCorrected d (G₁ d) s (G₁ s)) := measurable_corrected_phase d (G₁ d) hG₁
  -- Part 1: Far ΔW multiplier ≤ 6 r
  have hP1 : (1 / (4 * Real.pi * d * L)) *
      (∫ s in (4 * d)..Real.pi, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
      6 * r := by
    let g1 : ℝ → ℝ := fun s => (6 * r * d) * 1 + (48 * r * d) * s⁻¹
    have hg1_int : IntervalIntegrable g1 volume (4 * d) Real.pi :=
      ((continuous_const.intervalIntegrable _ _).const_mul _).add (hinv_int.const_mul _)
    have hpt : ∀ s ∈ Ioc (4 * d) Real.pi,
        Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)| ≤ g1 s := by
      intro s hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨by linarith [hs.1], hs.2⟩
      have hexp : Real.exp (-(G₁ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hsm])
      have hdW := (far_deltaWK_bounds_wide hd hs.1.le hs.2 hr0 hr1 ht0_nn ht0_cone ht1_nn
        (h0_nn s hsm) (h0_cap s hsm) (h1_nn s hsm) hdt (hdiff s hsm)).1
      refine (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (hdW.trans_eq ?_)
      dsimp only [g1]; ring
    have hf_int : IntervalIntegrable
        (fun s => Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) volume (4 * d) Real.pi := by
      have hm : Measurable (fun s => Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) :=
        (Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmW1.sub hmW0))
      refine hg1_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hd4] at hs
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact hpt s hs
    have hmono : (∫ s in (4 * d)..Real.pi, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
        ∫ s in (4 * d)..Real.pi, g1 s := by
      rw [intervalIntegral.integral_of_le hd4, intervalIntegral.integral_of_le hd4]
      refine integral_mono_ae hf_int.1 hg1_int.1 ?_
      show ∀ᵐ s ∂volume.restrict (Ioc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall hpt
    have hg1_val : (∫ s in (4 * d)..Real.pi, g1 s) ≤ r * d * (6 * Real.pi + 48 * L) := by
      dsimp only [g1]
      rw [intervalIntegral.integral_add ((continuous_const.intervalIntegrable _ _).const_mul _) (hinv_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hconst_le (by positivity : (0 : ℝ) ≤ 6 * r * d)
      have h2 := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 48 * r * d)
      linarith only [h1, h2]
    have hstep1 : (1 / (4 * Real.pi * d * L)) *
        (∫ s in (4 * d)..Real.pi, Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|) ≤
        (1 / (4 * Real.pi * d * L)) * (r * d * (6 * Real.pi + 48 * L)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hg1_val) (by positivity)
    have heq : (1 / (4 * Real.pi * d * L)) * (r * d * (6 * Real.pi + 48 * L)) =
        ((6 * Real.pi + 48 * L) / (4 * Real.pi * L)) * r := by
      field_simp [hd.ne', Real.pi_pos.ne', hL_pos.ne']; ring
    have hstep2 := mul_le_mul_of_nonneg_right hc1 hr0.le
    linarith only [hstep1, heq, hstep2]
  -- Part 2: Far density multiplier ≤ 10 r
  have hP2 : (1 / (4 * Real.pi * d * L)) *
      (∫ s in (4 * d)..Real.pi, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
      10 * r := by
    let g2 : ℝ → ℝ := fun s => (12 * r * d) * s + (20 * r * d) * 1
    have hg2_int : IntervalIntegrable g2 volume (4 * d) Real.pi :=
      ((continuous_id.intervalIntegrable _ _).const_mul _).add ((continuous_const.intervalIntegrable _ _).const_mul _)
    have hpt : ∀ s ∈ Ioc (4 * d) Real.pi,
        |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)| ≤ g2 s := by
      intro s hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨by linarith [hs.1], hs.2⟩
      have hexp : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ r * s :=
        (abs_exp_neg_sub_le (h1_nn s hsm) (h0_nn s hsm)).trans (hdiff s hsm)
      have hW0 := (far_baseline_WK_bounds_wide hd hs.1.le hs.2 ht0_nn ht0_cone (h0_nn s hsm) (h0_cap s hsm)).2.1
      have hmul := mul_le_mul hexp hW0 (abs_nonneg _) (mul_nonneg hr0.le (by linarith [hs.1]))
      have heq : r * s * (12 * d + 20 * d / s) = g2 s := by
        dsimp only [g2]; field_simp [show s ≠ 0 by linarith [hs.1]]; ring
      exact hmul.trans_eq heq
    have hf_int : IntervalIntegrable
        (fun s => |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) volume (4 * d) Real.pi := by
      have hm : Measurable (fun s => |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) :=
        (continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
          (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmW0)
      refine hg2_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hd4] at hs
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hpt s hs
    have hmono : (∫ s in (4 * d)..Real.pi, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
        ∫ s in (4 * d)..Real.pi, g2 s := by
      rw [intervalIntegral.integral_of_le hd4, intervalIntegral.integral_of_le hd4]
      refine integral_mono_ae hf_int.1 hg2_int.1 ?_
      show ∀ᵐ s ∂volume.restrict (Ioc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall hpt
    have hg2_val : (∫ s in (4 * d)..Real.pi, g2 s) ≤ r * d * (6 * Real.pi ^ 2 + 20 * Real.pi) := by
      dsimp only [g2]
      rw [intervalIntegral.integral_add (hid_int.const_mul _) (hconst_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hid_le (by positivity : (0 : ℝ) ≤ 12 * r * d)
      have h2 := mul_le_mul_of_nonneg_left hconst_le (by positivity : (0 : ℝ) ≤ 20 * r * d)
      linarith only [h1, h2]
    have hstep1 : (1 / (4 * Real.pi * d * L)) *
        (∫ s in (4 * d)..Real.pi, |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|) ≤
        (1 / (4 * Real.pi * d * L)) * (r * d * (6 * Real.pi ^ 2 + 20 * Real.pi)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hg2_val) (by positivity)
    have heq : (1 / (4 * Real.pi * d * L)) * (r * d * (6 * Real.pi ^ 2 + 20 * Real.pi)) =
        ((6 * Real.pi ^ 2 + 20 * Real.pi) / (4 * Real.pi * L)) * r := by
      field_simp [hd.ne', Real.pi_pos.ne', hL_pos.ne']; ring
    have hstep2 := mul_le_mul_of_nonneg_right hc2 hr0.le
    linarith only [hstep1, heq, hstep2]
  -- Part 3: Far ΔK source ≤ (11 + 50) r
  have hP3 : (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (4 * d)..Real.pi, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      (11 + 50) * r := by
    let g3 : ℝ → ℝ := fun s => ((42 + 552) * r * d ^ 2) * s⁻¹ + ((13 * r * d ^ 2) * s + ((9 + 23) * r * d ^ 2) * 1)
    have hg3_int : IntervalIntegrable g3 volume (4 * d) Real.pi :=
      (hinv_int.const_mul _).add
        (((continuous_id.intervalIntegrable _ _).const_mul _).add ((continuous_const.intervalIntegrable _ _).const_mul _))
    have hpt : ∀ s ∈ Ioc (4 * d) Real.pi,
        s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|) ≤ g3 s := by
      intro s hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨by linarith [hs.1], hs.2⟩
      have hexp : Real.exp (-(G₁ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hsm])
      have hdK := (far_deltaWK_bounds_wide hd hs.1.le hs.2 hr0 hr1 ht0_nn ht0_cone ht1_nn
        (h0_nn s hsm) (h0_cap s hsm) (h1_nn s hsm) hdt (hdiff s hsm)).2
      have hmul : s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|) ≤
          s * (r * d * (42 * d / s ^ 2 + 13 * d + 9 * d / s) + r * s * (552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2)) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hexp).trans hdK) (by linarith [hs.1])
      have heq : s * (r * d * (42 * d / s ^ 2 + 13 * d + 9 * d / s) +
          r * s * (552 * d ^ 2 / s ^ 3 + 23 * d ^ 2 / s ^ 2)) = g3 s := by
        dsimp only [g3]; field_simp [show s ≠ 0 by linarith [hs.1]]; ring
      exact hmul.trans_eq heq
    have hf_int : IntervalIntegrable
        (fun s => s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|))
        volume (4 * d) Real.pi := by
      have hm : Measurable (fun s => s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) :=
        measurable_id.mul ((Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmK1.sub hmK0)))
      refine hg3_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hd4] at hs
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))]
      exact hpt s hs
    have hmono : (∫ s in (4 * d)..Real.pi, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        ∫ s in (4 * d)..Real.pi, g3 s := by
      rw [intervalIntegral.integral_of_le hd4, intervalIntegral.integral_of_le hd4]
      refine integral_mono_ae hf_int.1 hg3_int.1 ?_
      show ∀ᵐ s ∂volume.restrict (Ioc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall hpt
    have hg3_val : (∫ s in (4 * d)..Real.pi, g3 s) ≤
        r * d ^ 2 * ((42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) + (552 * L + 23 * Real.pi)) := by
      dsimp only [g3]
      rw [intervalIntegral.integral_add (hinv_int.const_mul _)
          ((hid_int.const_mul _).add (hconst_int.const_mul _)),
        intervalIntegral.integral_add (hid_int.const_mul _) (hconst_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ (42 + 552) * r * d ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hid_le (by positivity : (0 : ℝ) ≤ 13 * r * d ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hconst_le (by positivity : (0 : ℝ) ≤ (9 + 23) * r * d ^ 2)
      linarith only [h1, h2, h3]
    have hstep1 : (1 / (4 * Real.pi * d ^ 2 * L)) *
        (∫ s in (4 * d)..Real.pi, s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        (1 / (4 * Real.pi * d ^ 2 * L)) *
          (r * d ^ 2 * ((42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) + (552 * L + 23 * Real.pi))) :=
      mul_le_mul_of_nonneg_left (hmono.trans hg3_val) (by positivity)
    have heq : (1 / (4 * Real.pi * d ^ 2 * L)) *
        (r * d ^ 2 * ((42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) + (552 * L + 23 * Real.pi))) =
        ((42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) / (4 * Real.pi * L) +
         (552 * L + 23 * Real.pi) / (4 * Real.pi * L)) * r := by
      field_simp [hd.ne', Real.pi_pos.ne', hL_pos.ne']; ring
    have hstep2 : ((42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) / (4 * Real.pi * L) +
        (552 * L + 23 * Real.pi) / (4 * Real.pi * L)) * r ≤ (11 + 50) * r :=
      mul_le_mul_of_nonneg_right (add_le_add hc3 hc4) hr0.le
    linarith only [hstep1, heq, hstep2]
  -- Part 4: Far density source ≤ 25 r
  have hP4 : (1 / (4 * Real.pi * d ^ 2 * L)) *
      (∫ s in (4 * d)..Real.pi, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
      25 * r := by
    let g4 : ℝ → ℝ := fun s => (45 * r * d ^ 2) * 1 + ((12 * r * d ^ 2) * s ^ 2 + (8 * r * d ^ 2) * s)
    have hg4_int : IntervalIntegrable g4 volume (4 * d) Real.pi :=
      ((continuous_const.intervalIntegrable _ _).const_mul _).add
        ((((continuous_pow 2).intervalIntegrable _ _).const_mul _).add ((continuous_id.intervalIntegrable _ _).const_mul _))
    have hpt : ∀ s ∈ Ioc (4 * d) Real.pi,
        s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|) ≤ g4 s := by
      intro s hs
      have hsm : s ∈ Ioc (0 : ℝ) Real.pi := ⟨by linarith [hs.1], hs.2⟩
      have hexp : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ r * s :=
        (abs_exp_neg_sub_le (h1_nn s hsm) (h0_nn s hsm)).trans (hdiff s hsm)
      have hK0 := (far_baseline_WK_bounds_wide hd hs.1.le hs.2 ht0_nn ht0_cone (h0_nn s hsm) (h0_cap s hsm)).2.2
      have hmul : s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|) ≤
          s * (r * s * (d ^ 2 * (45 / s ^ 2 + 12 + 8 / s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hexp hK0 (abs_nonneg _) (mul_nonneg hr0.le (by linarith [hs.1]))) (by linarith [hs.1])
      have heq : s * (r * s * (d ^ 2 * (45 / s ^ 2 + 12 + 8 / s))) = g4 s := by
        dsimp only [g4]; field_simp [show s ≠ 0 by linarith [hs.1]]; ring
      exact hmul.trans_eq heq
    have hf_int : IntervalIntegrable
        (fun s => s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|))
        volume (4 * d) Real.pi := by
      have hm : Measurable (fun s => s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) :=
        measurable_id.mul ((continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
          (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmK0))
      refine hg4_int.mono_fun' hm.aestronglyMeasurable ?_
      show ∀ᵐ s ∂volume.restrict (uIoc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hd4] at hs
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
      exact hpt s hs
    have hmono : (∫ s in (4 * d)..Real.pi, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        ∫ s in (4 * d)..Real.pi, g4 s := by
      rw [intervalIntegral.integral_of_le hd4, intervalIntegral.integral_of_le hd4]
      refine integral_mono_ae hf_int.1 hg4_int.1 ?_
      show ∀ᵐ s ∂volume.restrict (Ioc (4 * d) Real.pi), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall hpt
    have hg4_val : (∫ s in (4 * d)..Real.pi, g4 s) ≤
        r * d ^ 2 * (45 * Real.pi + 4 * Real.pi ^ 3 + 4 * Real.pi ^ 2) := by
      dsimp only [g4]
      rw [intervalIntegral.integral_add (hconst_int.const_mul _)
          ((hsq_int.const_mul _).add (hid_int.const_mul _)),
        intervalIntegral.integral_add (hsq_int.const_mul _) (hid_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hconst_le (by positivity : (0 : ℝ) ≤ 45 * r * d ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 12 * r * d ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hid_le (by positivity : (0 : ℝ) ≤ 8 * r * d ^ 2)
      linarith only [h1, h2, h3]
    have hstep1 : (1 / (4 * Real.pi * d ^ 2 * L)) *
        (∫ s in (4 * d)..Real.pi, s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)) ≤
        (1 / (4 * Real.pi * d ^ 2 * L)) *
          (r * d ^ 2 * (45 * Real.pi + 4 * Real.pi ^ 3 + 4 * Real.pi ^ 2)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hg4_val) (by positivity)
    have heq : (1 / (4 * Real.pi * d ^ 2 * L)) *
        (r * d ^ 2 * (45 * Real.pi + 4 * Real.pi ^ 3 + 4 * Real.pi ^ 2)) =
        ((45 * Real.pi + 4 * Real.pi ^ 3 + 4 * Real.pi ^ 2) / (4 * Real.pi * L)) * r := by
      field_simp [hd.ne', Real.pi_pos.ne', hL_pos.ne']; ring
    have hstep2 := mul_le_mul_of_nonneg_right hc5 hr0.le
    linarith only [hstep1, heq, hstep2]
  exact ⟨hP1, hP2, hP3, hP4⟩

#print axioms far_baseline_WK_bounds_wide
#print axioms far_deltaWK_bounds_wide
#print axioms far_boundary_integrals_wide
end VortexM2
