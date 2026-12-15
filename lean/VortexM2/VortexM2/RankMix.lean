import VortexM2.RankPairs

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

def Joint (R : Rows) :=
  Measurable (fun p : ℝ × ℝ => R (clampPhase p.1) p.2)

def Mass (R : Rows) (B : ℝ) :=
  ∀ x, (∫ s, |R x s| ∂phaseMeasure) ≤ B

def product (R : Rows) (K : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  K p.1 * R (clampPhase p.1) p.2

def mix (R : Rows) (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t, K t * R (clampPhase t) s ∂phaseMeasure

variable {B : ℝ}

theorem prod_int (hj : Joint R) (hr : Valid R) (hb : Mass R B)
    (hk : Integrable K phaseMeasure) :
    Integrable (product R K) (phaseMeasure.prod phaseMeasure) := by
  have hm : AEStronglyMeasurable (product R K) (phaseMeasure.prod phaseMeasure) :=
    hk.aestronglyMeasurable.fst.mul (Measurable.aestronglyMeasurable hj)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards with t
    exact (hr (clampPhase t)).const_mul (K t)
  refine (hk.abs.mul_const B).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [product,Real.norm_eq_abs,abs_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb (clampPhase t)) (abs_nonneg (K t))

theorem mix_row (hi : Integrable (product R K) (phaseMeasure.prod phaseMeasure))
    (he : ∀ f x, (T f).1 x = pair (R x) f) (f : WeightedBanach) :
    pair (mix R K) f = pair K (T f) := by
  let g := fun t s => K t * R (clampPhase t) s * f.1 (clampPhase s)
  have hh : Integrable (Function.uncurry g) (phaseMeasure.prod phaseMeasure) := by
    have hf := (f.1.continuous.comp clampPhase_continuous).aestronglyMeasurable (μ := phaseMeasure)
    refine (hi.norm.mul_const ‖f‖).mono' (hi.aestronglyMeasurable.mul hf.snd) ?_
    filter_upwards with p
    dsimp only [Function.uncurry,g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f.1 _) (norm_nonneg _)
  rw [pair,pair]
  simp_rw [mix,← integral_mul_const,he,pair,← integral_const_mul,← mul_assoc]
  exact (integral_integral_swap (f := g) hh).symm

end
end VortexM2.Rank
