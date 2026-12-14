import VortexM2.Center34Data
import VortexM2.MfoldScalar
import VortexM2.NormalizedDirectional
import VortexM2.RoundedBudgets

open Set Filter Topology
namespace VortexM2.Low
noncomputable section

abbrev E := WeightedBanach
def region := Metric.closedBall (0:E) radius34
def graph (c : List ℚ) (x : E) := trialProfile (clampedCandidate c) (weightedBanachEquiv x)
def Small (c : List ℚ) := (c.map abs).sum ≤ 3/5

variable {c : List ℚ} {x : E}

theorem mem : (0:E) ∈ region := Metric.mem_closedBall_self (by norm_num [radius34])

theorem cone (hc : Small c) {s : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) :
    s/5 ≤ clampedCandidate c s ∧ clampedCandidate c s ≤ (8/5)*s := by
  rw [show clampedCandidate c s = candidateProfile c s from
    clampedCandidate_matches c (⟨s,hs.le,hπ⟩ : PhaseInterval)]
  obtain ⟨hz,hz1⟩ := centerZ_range hs hπ
  have hp : |centerPolynomial c (centerZ s)| ≤ 3/5 := by
    have h := weighted_abs_tail c 0 hz.le hz1
    rw [QPoly.eval_weightedCheb] at h
    simp only [zero_add,centerPolynomial] at h
    unfold Small at hc
    exact h.trans ((show ((c.map abs).sum:ℝ) ≤ ((3/5:ℚ):ℝ) from
      Rat.cast_le.mpr hc).trans (by norm_num))
  have hm : |centerZ s * centerPolynomial c (centerZ s)| ≤ 3/5 := by
    rw [abs_mul,abs_of_pos hz]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz1).trans hp
  have ha : s/2 ≤ centerA s := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
      (show s ≤ 1/2 * (2*Real.pi) by linarith)
    unfold centerA
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  have hb : centerA s ≤ s := mul_le_of_le_one_right hs.le
    (sub_le_self _ (div_nonneg hs.le (by positivity)))
  have hl := abs_le.mp hm
  have ha0 : 0 ≤ centerA s := by linarith
  unfold candidateProfile
  constructor
  · exact le_trans (by linarith : s/5 ≤ centerA s * (2/5))
      (mul_le_mul_of_nonneg_left (by linarith [hl.2]) ha0)
  · exact (mul_le_mul_of_nonneg_left (by linarith [hl.1] :
      1-centerZ s*centerPolynomial c (centerZ s) ≤ 8/5) ha0).trans (by linarith)

theorem tube (hc : Small c) (hx : x ∈ region) (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) :
    s/10 ≤ graph c x s ∧ graph c x s ≤ 2*s := by
  have h := cone hc hs.1 hs.2
  have hr : ‖x‖ ≤ radius34 := by simpa [region,Metric.mem_closedBall] using hx
  have he := abs_le.mp ((extendedPerturbation_abs_le (weightedBanachEquiv x) hs.1.le).trans
    (mul_le_mul_of_nonneg_right (show ‖(weightedBanachEquiv x).1‖ ≤ radius34 from hr) hs.1.le))
  unfold graph trialProfile
  unfold radius34 at he
  constructor <;> linarith [h.1,h.2,he.1,he.2,hs.1]

theorem profile (hc : Small c) (hx : x ∈ region) : Sector.Profile (graph c x) := by
  refine ⟨(clampedCandidate_continuous c).add (extendedPerturbation_continuous _),
    ?_,fun d hd hπ => lt_of_lt_of_le (by positivity : 0 < d/10) (tube hc hx d ⟨hd,hπ⟩).1,
    trialProfile_endpoint_deriv (clampedCandidate_right_derivative _) _⟩
  simp [graph,trialProfile_endpoint]

theorem ratio {G : ℝ → ℝ} (g : Sector.Profile G) :
    Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp g.corner
  have he : Ici (0:ℝ) \ {0} = Ioi 0 := by
    ext d
    simp only [mem_diff,mem_Ici,mem_singleton_iff,mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
  rw [he] at h
  exact h.congr' (Eventually.of_forall fun d => by rw [slope_def_field,g.zero,sub_zero,sub_zero])

theorem profile34 (m : ℕ) (_hm : m = 3 ∨ m = 4) (hx : x ∈ region) :
    Sector.Profile (graph (if m = 3 then c3 else c4) x) := by
  apply profile _ hx
  split
  · exact c3_sum
  · exact c4_sum

#print axioms tube
#print axioms profile34
end
end VortexM2.Low
