import VortexM2.CandidateBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
namespace VortexM2

/-- Compactified Mellin auxiliary functions from `eq:mellin-aux`. -/
noncomputable def mellinQ (P : ℝ → ℝ) (z : ℝ) : ℝ := 1 - z * P z
noncomputable def mellinC (q : ℝ) : ℝ := 2 * q / (1 + q ^ 2)
noncomputable def mellinF0 (P : ℝ → ℝ) (z : ℝ) : ℝ := (P z) ^ 2 / (1 + (mellinQ P z) ^ 2)

/-- Exact algebraic identity `eq:exact-c-f0`: `c(q(z)) = 1 - z² f₀(z)`. -/
theorem mellin_c_f0_identity (P : ℝ → ℝ) (z : ℝ) :
    mellinC (mellinQ P z) = 1 - z ^ 2 * mellinF0 P z := by
  unfold mellinC mellinF0 mellinQ
  have hpos : 0 < 1 + (1 - z * P z) ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

/-- Exact corner logarithmic divergence cancellation in `prop:mellin-reduction` Step 3:
when `w = ℓ⁻¹` (`ℓ ≠ 0`) and `p = 1 - w * P`, `(1 - p²) * ℓ = 2 P - w P²`. -/
theorem mellin_log_divergence_cancellation {ℓ P : ℝ} (hℓ : ℓ ≠ 0) :
    let w := ℓ⁻¹
    let p := 1 - w * P
    (1 - p ^ 2) * ℓ = 2 * P - w * P ^ 2 := by
  dsimp only
  field_simp [hℓ]
  ring

/-- Exact outer `t²` cancellation in `prop:mellin-reduction` Step 2:
combining `(d² - t²)/(4π) * (B_δ - (π - δ) + b * I_δ)` with `(b / 2) * t² * (I_δ / (2π))`
eliminates `t² * I_δ` identically, leaving `(b / 2) * d² * (I_δ / (2π))`. -/
theorem mellin_outer_t2_cancellation (d t b B_δ δ I_δ : ℝ) :
    ((d ^ 2 - t ^ 2) / (4 * Real.pi)) * (B_δ - (Real.pi - δ) + b * I_δ) +
      (b / 2) * t ^ 2 * (I_δ / (2 * Real.pi)) =
    ((d ^ 2 - t ^ 2) / (4 * Real.pi)) * (B_δ - (Real.pi - δ)) +
      (b / 2) * d ^ 2 * (I_δ / (2 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Exact inverse-log coordinate difference identity from `prop:mellin-reduction` Step 1:
for `0 < s < 2π`, `z(s) - z̃(s) = z(s) * z̃(s) * log(1 - s / (2π))` where
`z(s) = (1 - log(2 s (1 - s/(2π)) / π))⁻¹` and `z̃(s) = (1 - log(2 s / π))⁻¹`. -/
theorem mellin_inv_log_diff {s : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) :
    let zTilde := (1 - Real.log (2 * s / Real.pi))⁻¹
    centerZ s - zTilde = centerZ s * zTilde * Real.log (1 - s / (2 * Real.pi)) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 < 1 - s / (2 * Real.pi) := by
    have : s / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h2s : 0 < 2 * s / Real.pi := by positivity
  have harg_eq : centerArg s = (2 * s / Real.pi) * (1 - s / (2 * Real.pi)) := by
    unfold centerArg centerA
    field_simp [hpi.ne']
    ring
  have hlog_split : Real.log (centerArg s) =
      Real.log (2 * s / Real.pi) + Real.log (1 - s / (2 * Real.pi)) := by
    rw [harg_eq, Real.log_mul h2s.ne' hfac.ne']
  have hlog2s_le : Real.log (2 * s / Real.pi) ≤ Real.log 2 := by
    apply Real.log_le_log h2s
    rw [div_le_iff₀ hpi]
    linarith
  have hden2 : 1 - Real.log (2 * s / Real.pi) ≠ 0 := by
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  have hden1 : 1 - Real.log (centerArg s) ≠ 0 := by
    have hz := (centerZ_range hs hsπ).1
    rw [centerZ, if_neg hs.ne'] at hz
    exact (inv_pos.mp hz).ne'
  rw [centerZ, if_neg hs.ne']
  have hdiff : (1 - Real.log (centerArg s))⁻¹ - (1 - Real.log (2 * s / Real.pi))⁻¹ =
      (1 - Real.log (centerArg s))⁻¹ * (1 - Real.log (2 * s / Real.pi))⁻¹ *
        ((1 - Real.log (2 * s / Real.pi)) - (1 - Real.log (centerArg s))) := by
    field_simp [hden1, hden2]
  rw [hdiff, hlog_split]
  ring

/-- Derivative of `s ↦ (1 - log(2 s / π))⁻¹` giving `ds / s = dz̃ / z̃²` (`eq:exact-c-f0`). -/
theorem mellin_zTilde_hasDerivAt {s : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) :
    HasDerivAt (fun u => (1 - Real.log (2 * u / Real.pi))⁻¹)
      (((1 - Real.log (2 * s / Real.pi))⁻¹) ^ 2 / s) s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2s : 0 < 2 * s / Real.pi := by positivity
  have hden : 1 - Real.log (2 * s / Real.pi) ≠ 0 := by
    have hlog2s_le : Real.log (2 * s / Real.pi) ≤ Real.log 2 := by
      apply Real.log_le_log h2s
      rw [div_le_iff₀ hpi]; linarith
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  have hlin : HasDerivAt (fun u : ℝ => 2 * u / Real.pi) (2 / Real.pi) s := by
    convert ((hasDerivAt_id s).const_mul (2 : ℝ)).div_const Real.pi using 1
    ring
  have hlog : HasDerivAt (fun u : ℝ => Real.log (2 * u / Real.pi)) (1 / s) s := by
    convert (Real.hasDerivAt_log h2s.ne').comp s hlin using 1
    field_simp [hs.ne', hpi.ne']; ring
  have hsub : HasDerivAt (fun u : ℝ => 1 - Real.log (2 * u / Real.pi)) (-(1 / s)) s := by
    simpa using hlog.const_sub (1 : ℝ)
  convert hsub.inv hden using 1
  field_simp [hden, hs.ne']; ring

#print axioms mellin_c_f0_identity
#print axioms mellin_log_divergence_cancellation
#print axioms mellin_outer_t2_cancellation
#print axioms mellin_inv_log_diff
#print axioms mellin_zTilde_hasDerivAt
end VortexM2
