import VortexM2.JointOuter
import VortexM2.ShortCertificate
import VortexM2.WeightedBanach

open MeasureTheory Set Filter
namespace VortexM2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem newCoefficient_sum_le_three : (newCoefficients.map abs).sum ≤ 3 := by
  norm_num [newCoefficients, List.map, List.sum, abs_eq_max_neg, max_def]

theorem newCenter_upper_cone {d : ℝ} (hd : 0 < d) (hπ : d ≤ Real.pi) :
    clampedCandidate newCoefficients d ≤ 4*d := by
  have hD : d ∈ Icc (0:ℝ) Real.pi := ⟨hd.le,hπ⟩
  rw [show clampedCandidate newCoefficients d = candidateProfile newCoefficients d from
    clampedCandidate_matches newCoefficients (⟨d,hD⟩ : PhaseInterval)]
  obtain ⟨hz,hz1⟩ := centerZ_range hd hπ
  have hpoly : |centerPolynomial newCoefficients (centerZ d)| ≤ 3 := by
    have h := weighted_abs_tail newCoefficients 0 hz.le hz1
    rw [QPoly.eval_weightedCheb] at h
    simp only [zero_add, centerPolynomial] at h
    exact h.trans (by exact_mod_cast newCoefficient_sum_le_three)
  have hm : centerZ d * |centerPolynomial newCoefficients (centerZ d)| ≤ 3 :=
    (mul_le_of_le_one_left (abs_nonneg _) hz1).trans hpoly
  have hL : 1-centerZ d*centerPolynomial newCoefficients (centerZ d) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (centerPolynomial newCoefficients (centerZ d))) hz.le
    linarith
  have ha0 : 0 ≤ centerA d := by
    have h2 : 0 < 2*Real.pi := by positivity
    have hd' : d/(2*Real.pi) ≤ 1 := (div_le_iff₀ h2).mpr (by linarith)
    exact mul_nonneg hd.le (sub_nonneg.mpr hd')
  have ha1 : centerA d ≤ d := by
    unfold centerA
    exact mul_le_of_le_one_right hd.le (by linarith [div_nonneg hd.le (by positivity : 0 ≤ 2*Real.pi)])
  unfold candidateProfile
  exact (mul_le_mul_of_nonneg_left hL ha0).trans (by linarith)

theorem extendedPerturbation_abs_le (h : WeightedGraph) {s : ℝ} (hs : 0 ≤ s) :
    |extendedPerturbation h s| ≤ ‖h.1‖*s := by
  unfold extendedPerturbation
  rw [abs_mul, abs_of_nonneg hs, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hs
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h.1 (clampPhase s)

theorem extendedPerturbation_continuous (h : WeightedGraph) :
    Continuous (extendedPerturbation h) :=
  continuous_id.mul (h.1.continuous.comp clampPhase_continuous)

set_option maxHeartbeats 700000 in
theorem normalized_directional_newCenter (x h : WeightedBanach) (d : PhaseInterval)
    (hd : 0 < (d:ℝ)) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    let H := extendedPerturbation (weightedBanachEquiv h)
    HasDerivAt (fun q : ℝ => normalizedResidual (clampedCandidate newCoefficients)
      (weightedBanachEquiv (x+q • h)) d)
      (((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
        heightDerivativeNumerator d s (G s) (G d)*H d +
        H s*(Real.exp (-(G s))*kernelCorrected d (G d) s (G s)))) /
          ((d:ℝ)^2*endpointWeight d)) 0 := by
  dsimp only
  let xg := weightedBanachEquiv x
  let hg := weightedBanachEquiv h
  let G := trialProfile (clampedCandidate newCoefficients) xg
  let H := extendedPerturbation hg
  let L : ℝ := ‖hg.1‖
  let ε := (1:ℝ)/(8*(L+1))
  have hL0 : 0 ≤ L := norm_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hG : Measurable G := ((clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)).measurable
  have hH : Measurable H := (extendedPerturbation_continuous hg).measurable
  have hx' : ‖xg.1‖ ≤ radius := hx
  have hP (q : ℝ) (hq : q ∈ Metric.ball (0:ℝ) ε) (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) :
      0 ≤ G s+q*H s ∧ G s+q*H s ≤ 5*Real.pi ∧ G s+q*H s ≤ 5*s := by
    have hδ : |q| * L ≤ 1/8 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
      have hg : ε*(L+1) = 1/8 := by
        dsimp [ε]
        field_simp
        ring
      have hm := mul_le_mul_of_nonneg_right hq.le (by positivity : 0 ≤ L+1)
      nlinarith [abs_nonneg q]
    have hh : |q*H s| ≤ s/8 := by
      rw [abs_mul]
      calc
        |q| * |H s| ≤ |q| * (L*s) := mul_le_mul_of_nonneg_left
          (extendedPerturbation_abs_le _ hs.1.le) (abs_nonneg _)
        _ = (|q| * L)*s := by ring
        _ ≤ s/8 := by
          have h := mul_le_mul_of_nonneg_right hδ hs.1.le
          linarith
    have hX : |extendedPerturbation xg s| ≤ radius*s :=
      (extendedPerturbation_abs_le xg hs.1.le).trans (mul_le_mul_of_nonneg_right hx' hs.1.le)
    have hlow : s/2 ≤ clampedCandidate newCoefficients s := by
      let u : PhaseInterval := ⟨s,hs.1.le,hs.2⟩
      exact (newCenter_lower_cone u).trans_eq (clampedCandidate_matches newCoefficients u).symm
    have hhi := newCenter_upper_cone hs.1 hs.2
    have hr : 0 ≤ radius ∧ radius ≤ 1/8 := by norm_num [radius]
    have hXR := hX.trans (mul_le_mul_of_nonneg_right hr.2 hs.1.le)
    have hlo : 0 ≤ G s+q*H s := by dsimp [G,trialProfile]; linarith [(abs_le.mp hXR).1,(abs_le.mp hh).1,hs.1]
    have hupper : G s+q*H s ≤ 5*s := by dsimp [G,trialProfile]; linarith [(abs_le.mp hXR).2,(abs_le.mp hh).2,hs.1]
    exact ⟨hlo,hupper.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)),hupper⟩
  have hMain := unnormalizedResidual_joint_directional (T := 5*Real.pi) (Y := 5*Real.pi)
    (κ := 5) (L := L) (ε := ε) (a := H d) (t := G d)
    hG hH d.2 (by positivity) (by positivity) (by norm_num) hL0 hε
    (fun q hq => by
      have hh := hP q hq d ⟨hd,d.2.2⟩
      exact ⟨hh.1, by rw [abs_of_nonneg hh.1]; exact hh.2.1⟩)
    (fun s hs => extendedPerturbation_abs_le _ hs.1.le) hP
  have hdir := hMain.div_const ((d:ℝ)^2*endpointWeight d)
  have he (q s : ℝ) :
      trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv (x+q • h)) s =
        G s+q*H s := by
    change clampedCandidate newCoefficients s + s*(x.1 (clampPhase s)+q*h.1 (clampPhase s)) =
      (clampedCandidate newCoefficients s + s*x.1 (clampPhase s))+q*(s*h.1 (clampPhase s))
    ring
  have heq : (fun q : ℝ => normalizedResidual (clampedCandidate newCoefficients)
      (weightedBanachEquiv (x+q • h)) d) =
      fun q => unnormalizedResidual (fun s => G s+q*H s) d (G d+q*H d) /
        ((d:ℝ)^2*endpointWeight d) := by
    funext q
    unfold normalizedResidual
    rw [show trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv (x+q • h)) =
      (fun s => G s+q*H s) from funext (he q)]
  rw [heq]
  exact hdir

end VortexM2
#print axioms VortexM2.normalized_directional_newCenter
