import VortexM2.MfoldStreamSymmetry
import VortexM2.QuadrantIntegral
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Integrate the cyclotomic identity before reducing the angular interval.
The exceptional roots have measure zero, including on a singular observation ray. -/
open Set MeasureTheory
namespace VortexM2.Sector
noncomputable section

def missing (m : ℕ) (G : ℝ → ℝ) := Metric.ball (0:ℂ) 1 \ patchM m G

def pair (m : ℕ) (z w : ℂ) :=
  Real.log ‖z ^ m - w ^ m‖ + Real.log ‖z ^ m - (Complex.conjLIE w) ^ m‖

def orbit (m : ℕ) (z w : ℂ) := pair m 1 w - pair m z w

variable {m : ℕ} {G : ℝ → ℝ}

theorem missing_measurable (hm : 1 ≤ m) (hG : Continuous G) :
    MeasurableSet (missing m G) := measurableSet_ball.diff (patchM_isOpen hm hG).measurableSet

theorem missing_conj (m : ℕ) (G : ℝ → ℝ) (w : ℂ) :
    Complex.conjLIE w ∈ missing m G ↔ w ∈ missing m G := by
  simp only [missing,mem_diff,Metric.mem_ball,dist_zero_right,
    Complex.conjLIE.norm_map,patchM_conj]

theorem missing_rot (hm : 1 ≤ m) (G : ℝ → ℝ) {a : ℂ} (ha : a ^ m = 1) (w : ℂ) :
    a * w ∈ missing m G ↔ w ∈ missing m G := by
  simp only [missing,mem_diff,Metric.mem_ball,dist_zero_right,norm_mul,
    norm_eq_one_of_pow_eq_one hm ha,one_mul,patchM_root_rot hm G ha]

theorem integral_iso {S : Set ℂ} (hS : MeasurableSet S) (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (he : ∀ w, e w ∈ S ↔ w ∈ S) (f : ℂ → ℝ) :
    (∫ w in S, f (e w)) = ∫ w in S, f w := by
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (S.indicator f)
  have hi : (fun w => S.indicator f (e w)) = S.indicator (fun w => f (e w)) := by
    funext w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem ((he w).2 hw),indicator_of_mem hw]
    · rw [indicator_of_not_mem (fun h => hw ((he w).1 h)),indicator_of_not_mem hw]
  rw [hi,integral_indicator hS,integral_indicator hS] at h
  exact h

open Polynomial in
theorem cyclotomic_ae (hm : 1 ≤ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) :
    ∀ᵐ w : ℂ, Real.log ‖z ^ m - w ^ m‖ =
      ∑ k ∈ Finset.range m, Real.log ‖z - ζ^k * w‖ := by
  have hne : ∀ᵐ w : ℂ, ∀ k : ℕ, w ≠ z / ζ^k := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simp
  filter_upwards [hne] with w hw
  have hprod : z ^ m - w ^ m = ∏ k ∈ Finset.range m, (z - ζ^k * w) := by
    simpa only [eval_sub,eval_pow,eval_X,eval_C,eval_prod] using
      congrArg (eval z) (X_pow_sub_C_eq_prod hζ hm (rfl : w ^ m = w ^ m))
  rw [hprod,norm_prod,Real.log_prod]
  intro k _
  rw [norm_ne_zero_iff,sub_ne_zero]
  intro h
  have hp : ζ ^ k ≠ 0 := pow_ne_zero k (hζ.ne_zero (by omega))
  exact hw k ((eq_div_iff hp).mpr (by rw [mul_comm,h]))

theorem pair_integral (hm : 1 ≤ m) (hG : Continuous G) (z : ℂ) :
    IntegrableOn (pair m z) (missing m G) ∧
    (∫ w in missing m G, pair m z w) =
      2 * m * ∫ w in missing m G, Real.log ‖z - w‖ := by
  let S := missing m G
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (m:ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζk (k : ℕ) : (ζ ^ k) ^ m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  let e (k : ℕ) := unitComplexRotation (ζ ^ k) (norm_eq_one_of_pow_eq_one hm (hζk k))
  have he (k : ℕ) (w : ℂ) : e k w ∈ S ↔ w ∈ S := missing_rot hm G (hζk k) w
  let f (w : ℂ) := Real.log ‖z - w‖
  let L (w : ℂ) := Real.log ‖z ^ m - w ^ m‖
  have hS : MeasurableSet S := missing_measurable hm hG
  have hf : IntegrableOn f S := log_norm_integrableOn_of_bounded hS
    (Metric.isBounded_ball.subset diff_subset) z
  have hi (k : ℕ) (_ : k ∈ Finset.range m) : Integrable (fun w => f (e k w)) (volume.restrict S) :=
    integrableOn_comp_of_invariant f S (e k) hS (he k) hf
  have heq : L =ᵐ[volume.restrict S] fun w => ∑ k ∈ Finset.range m, f (e k w) :=
    ae_restrict_of_ae (cyclotomic_ae hm hζ z)
  have hL : IntegrableOn L S := (integrable_finset_sum _ hi).congr heq.symm
  have hsum : (∫ w in S, L w) = m * ∫ w in S, f w := by
    rw [integral_congr_ae heq,integral_finset_sum _ hi]
    simp only [fun k => integral_iso hS (e k) (he k) f,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul]
  have hC := integrableOn_comp_of_invariant L S Complex.conjLIE hS (missing_conj m G) hL
  refine ⟨hL.add hC,?_⟩
  change (∫ w in S, L w + L (Complex.conjLIE w)) = 2 * m * ∫ w in S, f w
  rw [integral_add hL hC,integral_iso hS Complex.conjLIE (missing_conj m G) L,hsum]
  ring

theorem orbit_integral (hm : 1 ≤ m) (hG : Continuous G) (z : ℂ) :
    IntegrableOn (orbit m z) (missing m G) ∧
    (∫ w in missing m G, orbit m z w) =
      2 * m * ((∫ w in missing m G, Real.log ‖(1:ℂ) - w‖) -
        ∫ w in missing m G, Real.log ‖z - w‖) := by
  obtain ⟨hi,he⟩ := pair_integral hm hG 1
  obtain ⟨hj,hd⟩ := pair_integral hm hG z
  refine ⟨hi.sub hj,?_⟩
  unfold orbit
  rw [integral_sub hi hj,he,hd,mul_sub]

#print axioms orbit_integral
end
end VortexM2.Sector
