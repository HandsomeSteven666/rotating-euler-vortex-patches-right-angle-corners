import VortexM2.GraphFrechetBridge
import VortexM2.NewtonDerivative
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem newCenter_domain_closedBall : newCenter_domain=Metric.closedBall (0:WeightedBanach) radius := by
  ext x
  simp [newCenter_domain,Metric.mem_closedBall,dist_zero_right]

theorem newCenter_residualZeros_of_derivative_caps
    (A : WeightedBanach →L[ℝ] WeightedBanach) (hA : Function.Injective A)
    (hcont : ∀ x∈newCenter_domain, ∀ ε>0, ∃ δ>0, ∀ y∈newCenter_domain,
      ‖y-x‖<δ → ‖newCenter_derivativeExtension y-newCenter_derivativeExtension x‖<ε)
    (hδ : ‖A (newCenter_residualExtension 0)‖≤preconditionerCap*residualCap)
    (hcap : ∀ x∈newCenter_domain, ‖newtonDerivative A (newCenter_derivativeExtension x)‖≤contractionCap) :
    ∃! x, x∈newCenter_domain ∧ newCenter_residualExtension x=0 := by
  let N := preconditionedNewton newCenter_residualExtension A
  let D := fun x => newtonDerivative A (newCenter_derivativeExtension x)
  have hn : dist (N 0) 0≤preconditionerCap*residualCap := by
    simpa [N,preconditionedNewton,dist_zero_right] using hδ
  have hd (x : WeightedBanach) (hx : x∈Metric.closedBall (0:WeightedBanach) radius) :
      HasFDerivWithinAt N (D x) (Metric.closedBall 0 radius) x := by
    rw [←newCenter_domain_closedBall] at hx ⊢
    have hh := newCenter_fderivWithin_of_norm_continuity x hx (hcont x hx)
    exact preconditionedNewton_deriv A _ hh
  have hnc (x : WeightedBanach) (hx : x∈Metric.closedBall (0:WeightedBanach) radius) : ‖D x‖≤contractionCap :=
    hcap x (by rwa [newCenter_domain_closedBall])
  have h := m2_exists_fixedPoint_of_graph_derivative N 0 D hn hd hnc
  have he (x : WeightedBanach) : N x=x ↔ newCenter_residualExtension x=0 := by
    unfold N preconditionedNewton
    simp only [sub_eq_self]
    constructor
    · intro hh
      apply hA
      simpa only [map_zero] using hh
    · intro hh
      rw [hh,map_zero]
  simpa only [←newCenter_domain_closedBall,he] using h

theorem newCenter_residualExtension_zero_unnormalized (x : WeightedBanach) (hx : x∈newCenter_domain)
    (hz : newCenter_residualExtension x=0) (d : PhaseInterval) (hd : 0<(d:ℝ)) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    unnormalizedResidual G d (G d)=0 := by
  have hh : ‖x‖≤radius := hx
  rw [newCenter_residualExtension,dif_pos hh] at hz
  have hz' := congrArg (fun h : WeightedBanach => h.1 d) hz
  change (newCenter_residualGraph x hh).1 d=0 at hz'
  rw [newCenter_residualGraph_apply x hh d hd] at hz'
  change normalizedResidual (clampedCandidate newCoefficients) (weightedBanachEquiv x) d=0 at hz'
  unfold normalizedResidual at hz'
  dsimp only at hz' ⊢
  exact (div_eq_zero_iff.mp hz').resolve_right (endpoint_weight_den_pos d hd).ne'

#print axioms newCenter_residualZeros_of_derivative_caps
#print axioms newCenter_residualExtension_zero_unnormalized
end VortexM2
