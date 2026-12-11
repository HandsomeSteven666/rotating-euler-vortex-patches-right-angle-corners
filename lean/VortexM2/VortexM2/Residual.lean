import VortexM2.WeightedGraph
import VortexM2.NewtonBall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace VortexM2

/-- Equations (2.3)–(2.4) specialized to m=2, b=1. Singular values
of total log/inverse functions still require separate a.e. justification. -/
def kernelN (s y : ℝ) : ℝ := Real.cosh y - Real.cos s
def kernelU (s y : ℝ) : ℝ := 1 + Real.sinh y / kernelN s y
def kernelDminus (d t s y : ℝ) : ℝ := Real.cosh (t - y) - Real.cos (s - d)
def kernelDplus (d t s y : ℝ) : ℝ := Real.cosh (t - y) - Real.cos (s + d)
def kernelW (d t s y : ℝ) : ℝ :=
  2*t + 2*Real.log (kernelN s y) - Real.log (kernelDminus d t s y) - Real.log (kernelDplus d t s y)
def correctionH (t : ℝ) : ℝ := 1 - Real.exp (-t)
def kernelCorrected (d t s y : ℝ) : ℝ := kernelW d t s y - 2*correctionH t*kernelU s y

def unnormalizedResidual (G : ℝ → ℝ) (d t : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (∫ s in (0 : ℝ)..Real.pi,
    ∫ y in (0 : ℝ)..G s, Real.exp (-y) * kernelCorrected d t s y)

def endpointWeight (d : ℝ) : ℝ := 1 + Real.log (Real.pi / d)

def normalizedResidual (G0 : ℝ → ℝ) (h : WeightedGraph) (d : PhaseInterval) : ℝ :=
  let G := trialProfile G0 h
  unnormalizedResidual G d (G d) / ((d : ℝ)^2 * endpointWeight d)

theorem endpointWeight_ge_one (d : PhaseInterval) (hd : 0 < (d : ℝ)) :
    1 ≤ endpointWeight d := by
  have hq : 1 ≤ Real.pi / (d : ℝ) := (le_div_iff₀ hd).mpr (by simpa using d.2.2)
  have h := Real.log_nonneg hq
  unfold endpointWeight
  linarith

theorem endpoint_weight_den_pos (d : PhaseInterval) (hd : 0 < (d : ℝ)) :
    0 < (d : ℝ)^2 * endpointWeight d :=
  mul_pos (pow_pos hd _) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (endpointWeight_ge_one d hd))

theorem normalized_zero_iff (G0 : ℝ → ℝ) (h : WeightedGraph) (d : PhaseInterval)
    (hd : 0 < (d : ℝ)) :
    normalizedResidual G0 h d = 0 ↔
      unnormalizedResidual (trialProfile G0 h) d (trialProfile G0 h d) = 0 := by
  simp [normalizedResidual, (endpoint_weight_den_pos d hd).ne']

theorem correctionH_deriv (t : ℝ) : HasDerivAt correctionH (Real.exp (-t)) t := by
  have he := (hasDerivAt_id t).neg.exp
  simpa [correctionH] using he.const_sub (1 : ℝ)

def angularMoment (G : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ s in (0 : ℝ)..Real.pi,
    ∫ y in (0 : ℝ)..G s, Real.exp (-y) * kernelU s y)

def angularVelocity (G : ℝ → ℝ) : ℝ := 1 / 2 - angularMoment G / 2

theorem angularVelocity_in_range {G : ℝ → ℝ} (hlo : 0 < angularMoment G)
    (hhi : angularMoment G < 1) : 0 < angularVelocity G ∧ angularVelocity G < 1 / 2 := by
  unfold angularVelocity
  constructor <;> linarith

theorem kernelN_pos_of_height_ne_zero (s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    0 < kernelN s y :=
  sub_pos.mpr ((Real.cos_le_one s).trans_lt (Real.one_lt_cosh.mpr hy))

theorem kernelDminus_pos_of_height_ne {d t s y : ℝ} (hy : t ≠ y) :
    0 < kernelDminus d t s y :=
  kernelN_pos_of_height_ne_zero (s-d) (sub_ne_zero.mpr hy)

theorem kernelDplus_pos_of_height_ne {d t s y : ℝ} (hy : t ≠ y) :
    0 < kernelDplus d t s y :=
  kernelN_pos_of_height_ne_zero (s+d) (sub_ne_zero.mpr hy)

/-- The twofold source-pair logarithmic reduction used in Lemma 2.1;
only the two singular points are excluded here. -/
theorem paired_log_norm {z w : ℂ} (hsub : z - w ≠ 0) (hadd : z + w ≠ 0) :
    Real.log ‖z-w‖ + Real.log ‖z+w‖ = Real.log ‖z^2-w^2‖ := by
  rw [show z^2 - w^2 = (z-w)*(z+w) by ring, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hsub) (norm_ne_zero_iff.mpr hadd)]

/-- Pointwise diagonal derivative W_t + W_y from Lemma 3.1.
The paired target-source differences remain invariant along this line. -/
theorem kernelW_diagonal_derivative (d t s y : ℝ) (hn : kernelN s y ≠ 0) :
    HasDerivAt (fun q : ℝ => kernelW d (t+q) s (y+q)) (2*kernelU s y) 0 := by
  have hl (c : ℝ) : HasDerivAt (fun q : ℝ => c + q) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add c
  have hN : HasDerivAt (fun q : ℝ => kernelN s (y + q)) (Real.sinh y) 0 := by
    have hC := (Real.hasDerivAt_cosh (y + 0)).comp 0 (hl y)
    simpa [kernelN, Function.comp_def] using hC.sub_const (Real.cos s)
  have hn' : kernelN s (y + 0) ≠ 0 := by simpa only [add_zero] using hn
  have hlog := (Real.hasDerivAt_log hn').comp 0 hN
  have hsimple := (((hl t).const_mul (2 : ℝ)).add (hlog.const_mul 2)).sub_const
    (Real.log (kernelDminus d t s y))
  have hsimple' := hsimple.sub_const (Real.log (kernelDplus d t s y))
  have hcoef : (2 : ℝ) * 1 + 2 * ((kernelN s (y + 0))⁻¹ * Real.sinh y) =
      2 * kernelU s y := by
    simp only [add_zero, kernelU, div_eq_mul_inv]
    ring
  rw [hcoef] at hsimple'
  convert hsimple' using 1
  ext q
  unfold kernelW kernelDminus kernelDplus
  rw [show t+q-(y+q)=t-y by ring]
  rfl

def zeroWeighted : WeightedGraph := ⟨0, rfl⟩

/-- Make explicit the remaining proof obligations: represent the pointwise
residual in the weighted function space, identify the preconditioned Newton
step, prove its actual bounds, and show that the preconditioner is injective. -/
theorem weighted_newton_yields_pointwise_root
    (G0 : ℝ → ℝ) (F N : WeightedGraph → WeightedGraph)
    (A : WeightedGraph → C(PhaseInterval, ℝ)) (c : WeightedGraph)
    (hrep : ∀ (h : WeightedGraph) (d : PhaseInterval), 0 < (d : ℝ) → (F h).1 d = normalizedResidual G0 h d)
    (hstep : ∀ h, (N h).1 = h.1 - A (F h))
    (hA : Function.Injective A) (hAz : A zeroWeighted = 0)
    (hδ : dist (N c) c ≤ preconditionerCap * residualCap)
    (hLip : ∀ x ∈ Metric.closedBall c radius, ∀ y ∈ Metric.closedBall c radius,
      dist (N x) (N y) ≤ contractionCap * dist x y) :
    ∃ h ∈ Metric.closedBall c radius, ∀ d : PhaseInterval, 0 < (d : ℝ) →
      unnormalizedResidual (trialProfile G0 h) d (trialProfile G0 h d) = 0 := by
  obtain ⟨h, ⟨hh, hfix⟩, _⟩ := m2_caps_imply_closedBall_fixedPoint N c hδ hLip
  have hs := hstep h
  rw [hfix] at hs
  have hz : A (F h) = 0 := by
    have hz' := congrArg (fun X : C(PhaseInterval, ℝ) => h.1 - X) hs
    simpa using hz'.symm
  have hF : F h = zeroWeighted := hA (hz.trans hAz.symm)
  refine ⟨h, hh, fun d hd => (normalized_zero_iff G0 h d hd).mp ?_⟩
  rw [← hrep h d hd, hF]
  rfl

end VortexM2
end
#print axioms VortexM2.normalized_zero_iff
#print axioms VortexM2.correctionH_deriv

#print axioms VortexM2.paired_log_norm
#print axioms VortexM2.angularVelocity_in_range

#print axioms VortexM2.kernelW_diagonal_derivative

#print axioms VortexM2.weighted_newton_yields_pointwise_root
