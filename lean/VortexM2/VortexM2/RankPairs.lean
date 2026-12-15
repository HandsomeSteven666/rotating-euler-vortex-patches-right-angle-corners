import VortexM2.RankLeft
import VortexM2.ScalarPhysical

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

def functional (h : Integrable K phaseMeasure) : WeightedBanach →L[ℝ] ℝ := by
  let L : WeightedBanach →ₗ[ℝ] ℝ := {
    toFun := pair K
    map_add' := by
      intro f g
      change (∫ s, K s * (f.1 (clampPhase s) + g.1 (clampPhase s)) ∂phaseMeasure) = _
      simp_rw [mul_add]
      exact integral_add (pair_int h f) (pair_int h g)
    map_smul' := by
      intro a f
      change (∫ s, K s * (a * f.1 (clampPhase s)) ∂phaseMeasure) = a * pair K f
      simp_rw [mul_left_comm _ a]
      exact integral_const_mul _ _ }
  exact L.mkContinuous (∫ s, |K s| ∂phaseMeasure)
    fun f => (Real.norm_eq_abs _).trans_le (pairing h f)

structure Factors (r : ℕ) where
  u : Fin r → WeightedBanach
  v : Fin r → ℝ → ℝ
  iv : ∀ i, Integrable (v i) phaseMeasure

namespace Factors
variable (p : Factors r)

def kernel (x : PhaseInterval) (s : ℝ) : ℝ := ∑ i, (p.u i).1 x * p.v i s

theorem valid : Valid p.kernel :=
  fun _ => integrable_finset_sum _ fun i _ => (p.iv i).const_mul _

def U : Coord r →L[ℝ] WeightedBanach :=
  ∑ i, (ContinuousLinearMap.proj i : Coord r →L[ℝ] ℝ).smulRight (p.u i)

def W : WeightedBanach →L[ℝ] Coord r :=
  ContinuousLinearMap.pi fun i => functional (p.iv i)

theorem row (f : WeightedBanach) (x : PhaseInterval) :
    ((p.U.comp p.W) f).1 x = pair (p.kernel x) f := by
  let L : WeightedBanach →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).comp weightedSubspace.subtypeL
  change L (p.U (p.W f)) = _
  unfold kernel
  rw [U,ContinuousLinearMap.sum_apply,map_sum,
    pair_sum (K := fun i s => (p.u i).1 x * p.v i s) (fun i => (p.iv i).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_const,mul_comm]
  rfl

end Factors

end
end VortexM2.Rank
