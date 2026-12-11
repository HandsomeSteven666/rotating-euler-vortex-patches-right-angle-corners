import VortexM2.FiniteInverseAllRows
import VortexM2.WoodburyOperator

namespace VortexM2

/-- Certified real upper bound `ε = 3772 / 10^6` on `‖I - R Q‖_∞` for the `m = 2` 128×128 block. -/
noncomputable def m2FiniteDefectCap : ℝ := 3772 / 1000000

/-- Certified real upper bound `20.998511` on `‖R‖_∞` for the `m = 2` 128×128 block. -/
noncomputable def m2FiniteRNormCap : ℝ := 20998511 / 1000000

theorem m2_finite_defect_lt_one : m2FiniteDefectCap < 1 := by
  norm_num [m2FiniteDefectCap]

theorem m2_all128_rowDefects_real (i : Fin 128) :
    ((fastRowDefect i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 24 < m2FiniteDefectCap := by
  have hInt : fastRowDefect i.1 < 3772000000000000000000 := m2_all128_rowDefects_lt i
  have hR : ((fastRowDefect i.1 : ℤ) : ℝ) < (3772000000000000000000 : ℝ) := by
    exact_mod_cast hInt
  unfold m2FiniteDefectCap
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem m2_all128_rowNorms_real (i : Fin 128) :
    ((fastRowNorm i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 12 ≤ m2FiniteRNormCap := by
  have hInt : fastRowNorm i.1 ≤ 20998511000000 := m2_all128_rowNorms_le i
  have hR : ((fastRowNorm i.1 : ℤ) : ℝ) ≤ (20998511000000 : ℝ) := by
    exact_mod_cast hInt
  unfold m2FiniteRNormCap
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Exact Neumann series remainder cap `ε / (1 - ε) * ‖R‖_∞ < 8 / 100`
and total inverse norm cap `(1 / (1 - ε)) * ‖R‖_∞ < 21.08` (`lem:woodbury`(ii)). -/
theorem m2_finite_neumann_caps :
    (m2FiniteDefectCap / (1 - m2FiniteDefectCap)) * m2FiniteRNormCap < 8 / 100 ∧
    (1 / (1 - m2FiniteDefectCap)) * m2FiniteRNormCap < 2108 / 100 := by
  constructor <;> norm_num [m2FiniteDefectCap, m2FiniteRNormCap]

/-- Banach-algebra left-inverse instantiation for the `m = 2` 128×128 block:
any `Q, R₀` in a Banach algebra with `‖1 - R₀ * Q‖ ≤ m2FiniteDefectCap` and `‖R₀‖ ≤ m2FiniteRNormCap`
and `‖(1 : R)‖ ≤ 1` admits a left inverse `B` with `B * Q = 1` and `‖B‖ < 21.08`. -/
theorem m2_finite_left_inverse_bound {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (Q R₀ : R) (h1 : ‖(1 : R)‖ ≤ 1)
    (hdef : ‖1 - R₀ * Q‖ ≤ m2FiniteDefectCap)
    (hR0 : ‖R₀‖ ≤ m2FiniteRNormCap) :
    ∃ B : R, B * Q = 1 ∧ ‖B‖ ≤ 2108 / 100 := by
  have hlt : ‖1 - R₀ * Q‖ < 1 := hdef.trans_lt m2_finite_defect_lt_one
  obtain ⟨B, hBQ, hBnorm⟩ := banach_left_inverse_of_defect Q R₀ hlt
  refine ⟨B, hBQ, ?_⟩
  have hden_pos : 0 < 1 - m2FiniteDefectCap := by norm_num [m2FiniteDefectCap]
  have hden_le : 1 - m2FiniteDefectCap ≤ 1 - ‖1 - R₀ * Q‖ := by linarith
  have hfrac : ‖(1 : R)‖ / (1 - ‖1 - R₀ * Q‖) ≤ 1 / (1 - m2FiniteDefectCap) := by
    calc
      ‖(1 : R)‖ / (1 - ‖1 - R₀ * Q‖) ≤ 1 / (1 - ‖1 - R₀ * Q‖) :=
        div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ 1 / (1 - m2FiniteDefectCap) :=
        div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
  have hmul : (‖(1 : R)‖ / (1 - ‖1 - R₀ * Q‖)) * ‖R₀‖ ≤
      (1 / (1 - m2FiniteDefectCap)) * m2FiniteRNormCap :=
    mul_le_mul hfrac hR0 (norm_nonneg R₀) (by positivity)
  exact hBnorm.trans (hmul.trans m2_finite_neumann_caps.2.le)

#print axioms m2_all128_rowDefects_real
#print axioms m2_all128_rowNorms_real
#print axioms m2_finite_neumann_caps
#print axioms m2_finite_left_inverse_bound
end VortexM2
