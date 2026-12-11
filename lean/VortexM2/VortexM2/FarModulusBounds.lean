import VortexM2.NearDensityModulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
namespace VortexM2

/-- Equation `eq:far-hessian`: for `0 < s ≤ π`, `0 < d`, `4 d ≤ s`, and `|α| ≥ (3 / 4) * s`,
`|α| ≤ π`, the Hessian norm bound `1 / kernelN α v ≤ 8 π² / (9 s²) ≤ 9 / s²`. -/
theorem far_hessian_bound {s α v : ℝ} (hs : 0 < s)
    (hα_lo : (3 / 4 : ℝ) * s ≤ |α|) (hα_hi : |α| ≤ Real.pi) :
    1 / kernelN α v ≤ 9 / s ^ 2 := by
  have hN_lo : (2 / Real.pi ^ 2) * α ^ 2 ≤ kernelN α v := by
    have h := kernelN_angular_minorant (s := α) (y := v) hα_hi
    exact h
  have hα_sq : ((3 / 4 : ℝ) * s) ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs α]
    exact pow_le_pow_left₀ (by positivity) hα_lo 2
  have hN_s : (9 / (8 * Real.pi ^ 2)) * s ^ 2 ≤ kernelN α v := by
    have h1 := mul_le_mul_of_nonneg_left hα_sq (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)
    have heq : (2 / Real.pi ^ 2) * ((3 / 4 : ℝ) * s) ^ 2 = (9 / (8 * Real.pi ^ 2)) * s ^ 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hNpos : 0 < kernelN α v := lt_of_lt_of_le (by positivity) hN_s
  have hstep1 : 1 / kernelN α v ≤ (8 * Real.pi ^ 2) / (9 * s ^ 2) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hN_s (by positivity : (0 : ℝ) ≤ 8 * Real.pi ^ 2)
    have heq : 8 * Real.pi ^ 2 * (9 / (8 * Real.pi ^ 2) * s ^ 2) = 9 * s ^ 2 := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hstep2 : (8 * Real.pi ^ 2) / (9 * s ^ 2) ≤ 9 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hpi2 : 8 * Real.pi ^ 2 < 81 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg s]
  exact hstep1.trans hstep2

/-- Exact far-source log-ratio bound: for `0 < d ≤ π / 4`,
`∫_{4d}^π (1 / s) ds = log(π / (4 d)) ≤ endpointWeight d`. -/
theorem far_inv_integral_le_endpointWeight {d : ℝ} (hd : 0 < d) :
    (∫ s in (4 * d)..Real.pi, s⁻¹) ≤ endpointWeight d := by
  have h4d : 0 < 4 * d := by positivity
  rw [integral_inv_of_pos h4d Real.pi_pos]
  have h1 : Real.pi / (4 * d) ≤ Real.pi / d :=
    div_le_div_of_nonneg_left Real.pi_pos.le hd (by linarith)
  have hlog : Real.log (Real.pi / (4 * d)) ≤ Real.log (Real.pi / d) :=
    Real.log_le_log (div_pos Real.pi_pos h4d) h1
  unfold endpointWeight
  linarith

/-- Exact far-source inverse-square integral: for `0 < d ≤ π / 4`,
`∫_{4d}^π (1 / s²) ds ≤ 1 / (4 d)`. -/
theorem far_inv_sq_integral_le {d : ℝ} (hd : 0 < d) :
    (∫ s in (4 * d)..Real.pi, (s ^ 2)⁻¹) ≤ 1 / (4 * d) := by
  have h4d : 0 < 4 * d := by positivity
  have hcont : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (uIcc (4 * d) Real.pi) := by
    intro s hs
    have hpos : 0 < s := lt_of_lt_of_le (lt_min h4d Real.pi_pos) hs.1
    exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hpos.ne')).continuousWithinAt
  have hftc : (∫ s in (4 * d)..Real.pi, (s ^ 2)⁻¹) = -(Real.pi⁻¹) - (-(4 * d)⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -(s⁻¹)) _ hcont.intervalIntegrable
    intro s hs
    have hpos : 0 < s := lt_of_lt_of_le (lt_min h4d Real.pi_pos) hs.1
    convert (hasDerivAt_inv hpos.ne').neg using 1
    ring
  rw [hftc]
  have hpi : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  rw [one_div]
  linarith

/-- Exact far-source five-term integral assembly for wide-cone Step 3 of `thm:moduli` (`b ≤ 1`):
1. `ΔW` multiplier term: `∫_{4d}^π (6 + 48/s) ds / (4π L(d)) ≤ 6`
2. `W₀` density multiplier term: `∫_{4d}^π s (12 + 20/s) ds / (4π L(d)) ≤ 10`
3. `K_t` integral term: `∫_{4d}^π s (42/s² + 13 + 9/s) ds / (4π L(d)) ≤ 11`
4. `K_y` integral term: `∫_{4d}^π s² (552/s³ + 23/s²) ds / (4π L(d)) ≤ 50`
5. `K₀` density integral term: `∫_{4d}^π s² (45/s² + 12 + 8/s) ds / (4π L(d)) ≤ 25`
Total far-source: `6 + 10 + 11 + 50 + 25 = 102`.
Combined wide-cone boundary operator modulus: `525 + 102 = 627 ≤ 650 = C_b`.
Combined wide-cone multiplier perturbation: `29 + 65 + 6 + 10 = 110`. -/
theorem far_modulus_wide_scalar_caps {d : ℝ} (hd : 0 < d) (hd4 : 4 * d ≤ Real.pi) :
    let L := endpointWeight d
    (6 * Real.pi + 48 * L) / (4 * Real.pi * L) ≤ 6 ∧
    (6 * Real.pi ^ 2 + 20 * Real.pi) / (4 * Real.pi * L) ≤ 10 ∧
    (42 * L + 13 * Real.pi ^ 2 / 2 + 9 * Real.pi) / (4 * Real.pi * L) ≤ 11 ∧
    (552 * L + 23 * Real.pi) / (4 * Real.pi * L) ≤ 50 ∧
    (45 * Real.pi + 4 * Real.pi ^ 3 + 4 * Real.pi ^ 2) / (4 * Real.pi * L) ≤ 25 ∧
    (6 : ℝ) + 10 + 11 + 50 + 25 = 102 ∧
    (525 : ℝ) + 102 ≤ 650 ∧
    (29 : ℝ) + 65 + 6 + 10 = 110 := by
  dsimp only
  have hL : 1 ≤ endpointWeight d :=
    endpointWeight_ge_one ⟨d, hd.le, by linarith⟩ hd
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hden : 0 < 4 * Real.pi * endpointWeight d := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [div_le_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg Real.pi]

#print axioms far_hessian_bound
#print axioms far_inv_integral_le_endpointWeight
#print axioms far_inv_sq_integral_le
#print axioms far_modulus_wide_scalar_caps
end VortexM2
