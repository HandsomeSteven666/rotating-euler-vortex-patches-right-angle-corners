import VortexM2.FiniteRankInverseBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Finset
open scoped BigOperators
namespace VortexM2

/-- Exact closed-form integral `eq:affine-abs` of `|(1 - u) A + u B|` on `[0, 1]`. -/
theorem affine_abs_integral_exact (A B : ℝ) :
    (∫ u in (0 : ℝ)..1, |(1 - u) * A + u * B|) =
      if 0 ≤ A * B then (|A| + |B|) / 2 else (A ^ 2 + B ^ 2) / (2 * (|A| + |B|)) := by
  have hint (a b : ℝ) : IntervalIntegrable (fun u : ℝ => (1 - u) * A + u * B) volume a b :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).intervalIntegrable a b
  have hlin (a b : ℝ) :
      (∫ u in a..b, ((1 - u) * A + u * B)) =
        (b - a) * A + (b ^ 2 - a ^ 2) / 2 * (B - A) := by
    have heq : (fun u : ℝ => (1 - u) * A + u * B) = fun u => A + (B - A) * u := by
      ext u; ring
    rw [heq, intervalIntegral.integral_add (f := fun _ : ℝ => A) (g := fun u : ℝ => (B - A) * u)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring
  split_ifs with hab
  · -- Same sign: A * B ≥ 0
    have hcases : (0 ≤ A ∧ 0 ≤ B) ∨ (A ≤ 0 ∧ B ≤ 0) := by
      rcases le_total 0 A with hA | hA
      · rcases eq_or_lt_of_le hA with rfl | hAp
        · rcases le_total 0 B with hB | hB
          · exact Or.inl ⟨le_rfl, hB⟩
          · exact Or.inr ⟨le_rfl, hB⟩
        · exact Or.inl ⟨hA, nonneg_of_mul_nonneg_right hab hAp⟩
      · rcases eq_or_lt_of_le hA with rfl | hAn
        · rcases le_total 0 B with hB | hB
          · exact Or.inl ⟨le_rfl, hB⟩
          · exact Or.inr ⟨le_rfl, hB⟩
        · exact Or.inr ⟨hA, nonpos_of_mul_nonneg_right hab hAn⟩
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hcongr : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => (1 - u) * A + u * B) (uIcc 0 1) := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact abs_of_nonneg (add_nonneg (mul_nonneg (by linarith [hu.2]) hA) (mul_nonneg hu.1 hB))
      rw [intervalIntegral.integral_congr hcongr, hlin, abs_of_nonneg hA, abs_of_nonneg hB]
      ring
    · have hcongr : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => -((1 - u) * A + u * B)) (uIcc 0 1) := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) hA)
          (mul_nonpos_of_nonneg_of_nonpos hu.1 hB))
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, hlin,
        abs_of_nonpos hA, abs_of_nonpos hB]
      ring
  · -- Opposite signs: A * B < 0
    push_neg at hab
    have hAB_pos : 0 < |A| + |B| := by
      have hAne : A ≠ 0 := fun h => by simp [h] at hab
      linarith [abs_pos.mpr hAne, abs_nonneg B]
    let u0 : ℝ := |A| / (|A| + |B|)
    have hu0_lo : 0 ≤ u0 := div_nonneg (abs_nonneg A) hAB_pos.le
    have hu0_hi : u0 ≤ 1 := (div_le_one hAB_pos).mpr (le_add_of_nonneg_right (abs_nonneg B))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((hint 0 u0).abs) ((hint u0 1).abs)).symm
    rw [hsplit]
    have hcases : (0 < A ∧ B < 0) ∨ (A < 0 ∧ 0 < B) := by
      rcases lt_trichotomy 0 A with hAp | rfl | hAn
      · exact Or.inl ⟨hAp, neg_of_mul_neg_right hab hAp.le⟩
      · simp at hab
      · exact Or.inr ⟨hAn, pos_of_mul_neg_right hab hAn.le⟩
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have habsA : |A| = A := abs_of_pos hA
      have habsB : |B| = -B := abs_of_neg hB
      have hu0_eq : u0 = A / (A - B) := by dsimp [u0]; rw [habsA, habsB]; ring
      have hden : 0 < A - B := by linarith
      have hc1 : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => (1 - u) * A + u * B) (uIcc 0 u0) := by
        intro u hu
        rw [uIcc_of_le hu0_lo] at hu
        apply abs_of_nonneg
        have h1 : u * (A - B) ≤ A := by
          have := mul_le_mul_of_nonneg_right hu.2 hden.le
          rw [hu0_eq, div_mul_cancel₀ A hden.ne'] at this
          exact this
        linarith
      have hc2 : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => -((1 - u) * A + u * B)) (uIcc u0 1) := by
        intro u hu
        rw [uIcc_of_le hu0_hi] at hu
        apply abs_of_nonpos
        have h1 : A ≤ u * (A - B) := by
          have := mul_le_mul_of_nonneg_right hu.1 hden.le
          rw [hu0_eq, div_mul_cancel₀ A hden.ne'] at this
          exact this
        linarith
      rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
        intervalIntegral.integral_neg, hlin, hlin, hu0_eq, habsA, habsB,
        show A + -B = A - B by ring]
      field_simp [hden.ne']
      ring
    · have habsA : |A| = -A := abs_of_neg hA
      have habsB : |B| = B := abs_of_pos hB
      have hu0_eq : u0 = (-A) / (B - A) := by dsimp [u0]; rw [habsA, habsB]; ring
      have hden : 0 < B - A := by linarith
      have hc1 : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => -((1 - u) * A + u * B)) (uIcc 0 u0) := by
        intro u hu
        rw [uIcc_of_le hu0_lo] at hu
        apply abs_of_nonpos
        have h1 : u * (B - A) ≤ -A := by
          have := mul_le_mul_of_nonneg_right hu.2 hden.le
          rw [hu0_eq, div_mul_cancel₀ (-A) hden.ne'] at this
          exact this
        linarith
      have hc2 : EqOn (fun u : ℝ => |(1 - u) * A + u * B|)
          (fun u => (1 - u) * A + u * B) (uIcc u0 1) := by
        intro u hu
        rw [uIcc_of_le hu0_hi] at hu
        apply abs_of_nonneg
        have h1 : -A ≤ u * (B - A) := by
          have := mul_le_mul_of_nonneg_right hu.1 hden.le
          rw [hu0_eq, div_mul_cancel₀ (-A) hden.ne'] at this
          exact this
        linarith
      rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
        intervalIntegral.integral_neg, hlin, hlin, hu0_eq, habsA, habsB,
        show -A + B = B - A by ring]
      field_simp [hden.ne']
      ring

/-- Exact preconditioner defect identity `eq:defect-identity`:
if `D_inv ∘ D_op = id`, `S_inv ∘ (id + P_N ∘ T) = id`, `DF0 = D_op ∘ (id + T) - M_res`,
and `A = S_inv ∘ D_inv`, then `id - A ∘ DF0 = -(S_inv ∘ (id - P_N) ∘ T) + A ∘ M_res`. -/
theorem woodbury_defect_identity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D_op D_inv S_inv P_N T M_res : X →L[ℝ] X)
    (hD : D_inv.comp D_op = ContinuousLinearMap.id ℝ X)
    (hS : S_inv.comp (ContinuousLinearMap.id ℝ X + P_N.comp T) = ContinuousLinearMap.id ℝ X) :
    let DF0 := D_op.comp (ContinuousLinearMap.id ℝ X + T) - M_res
    let A := S_inv.comp D_inv
    ContinuousLinearMap.id ℝ X - A.comp DF0 =
      -(S_inv.comp ((ContinuousLinearMap.id ℝ X - P_N).comp T)) + A.comp M_res := by
  dsimp only
  ext x
  have hDx (z : X) : D_inv (D_op z) = z := by
    have := congrArg (fun f : X →L[ℝ] X => f z) hD
    simpa using this
  have hSx : S_inv x + S_inv (P_N (T x)) = x := by
    have := congrArg (fun f : X →L[ℝ] X => f x) hS
    simpa [map_add] using this
  have hSx' : S_inv x = x - S_inv (P_N (T x)) := eq_sub_of_add_eq hSx
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.neg_apply, map_sub, map_add, hDx, hSx']
  abel

/-- Norm defect bound `eq:Z0-formula` from `woodbury_defect_identity`. -/
theorem woodbury_defect_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D_op D_inv S_inv P_N T M_res : X →L[ℝ] X)
    (hD : D_inv.comp D_op = ContinuousLinearMap.id ℝ X)
    (hS : S_inv.comp (ContinuousLinearMap.id ℝ X + P_N.comp T) = ContinuousLinearMap.id ℝ X) :
    let DF0 := D_op.comp (ContinuousLinearMap.id ℝ X + T) - M_res
    let A := S_inv.comp D_inv
    ‖ContinuousLinearMap.id ℝ X - A.comp DF0‖ ≤
      ‖S_inv.comp ((ContinuousLinearMap.id ℝ X - P_N).comp T)‖ + ‖A‖ * ‖M_res‖ := by
  dsimp only
  rw [woodbury_defect_identity D_op D_inv S_inv P_N T M_res hD hS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _

/-- Injectivity of `A = S_inv ∘ D_inv` when both factors have left inverses. -/
theorem woodbury_preconditioner_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D_op D_inv S_op S_inv : X →L[ℝ] X)
    (hD : D_op.comp D_inv = ContinuousLinearMap.id ℝ X)
    (hS : S_op.comp S_inv = ContinuousLinearMap.id ℝ X) :
    Function.Injective (S_inv.comp D_inv) := by
  intro x y hxy
  have h1 := congrArg S_op hxy
  have hSx (z : X) : S_op (S_inv z) = z := by
    have := congrArg (fun f : X →L[ℝ] X => f z) hS
    simpa using this
  have hDx (z : X) : D_op (D_inv z) = z := by
    have := congrArg (fun f : X →L[ℝ] X => f z) hD
    simpa using this
  simp only [ContinuousLinearMap.comp_apply, hSx] at h1
  have h2 := congrArg D_op h1
  simpa only [hDx] using h2

/-- Localized signed projection defect scalar combination (Lemma `lem:signed-defect` `eq:ZT-signed`):
if `0 ≤ p i`, `∑ i, p i ≤ 1`, `|r_val| ≤ τ`, and `|z_val i| ≤ z i` for all `i`,
then `|r_val - ∑ i, p i * z_val i| ≤ τ + ∑ i, p i * z i`. -/
theorem signed_defect_convex_bound {n : ℕ} {p z_val z : Fin n → ℝ} {r_val τ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : |r_val| ≤ τ) (hz : ∀ i, |z_val i| ≤ z i) :
    |r_val - ∑ i : Fin n, p i * z_val i| ≤ τ + ∑ i : Fin n, p i * z i := by
  refine (abs_sub _ _).trans (add_le_add hr ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hz i) (hp i)

#print axioms affine_abs_integral_exact
#print axioms woodbury_defect_identity
#print axioms woodbury_defect_norm_le
#print axioms woodbury_preconditioner_injective
#print axioms signed_defect_convex_bound
end VortexM2
