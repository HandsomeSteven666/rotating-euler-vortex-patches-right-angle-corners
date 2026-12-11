import VortexM2.ComplexPanelLogLower
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Set
namespace VortexM2

noncomputable def complexChebEval : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => z
  | n+2,z => 2*z*complexChebEval (n+1) z-complexChebEval n z

noncomputable def complexCenterPolynomial (z : ℂ) : ℂ :=
  (Finset.range newCoefficients.length).sum
    fun n => ((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n (2*z-1)

noncomputable def complexCenterA (d : ℂ) : ℂ := d*(1-d/(2*(Real.pi:ℂ)))
noncomputable def complexCenterArg (d : ℂ) : ℂ := 2*complexCenterA d/(Real.pi:ℂ)
noncomputable def complexCenterZ (d : ℂ) : ℂ := (1-Complex.log (complexCenterArg d))⁻¹
noncomputable def complexNewCenter (d : ℂ) : ℂ :=
  complexCenterA d*(1-complexCenterZ d*complexCenterPolynomial (complexCenterZ d))

theorem complexChebEval_real (n : ℕ) (r : ℝ) :
    complexChebEval n (r:ℂ) = (chebEval n r:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [complexChebEval,chebEval]
  | one => simp [complexChebEval,chebEval]
  | more n h0 h1 => simp [complexChebEval,chebEval,h0,h1]

theorem complexCenterPolynomial_real (r : ℝ) :
    complexCenterPolynomial (r:ℂ) = (centerPolynomial newCoefficients r:ℂ) := by
  unfold complexCenterPolynomial centerPolynomial
  push_cast
  simp only [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_ofNat,
    ← Complex.ofReal_one,complexChebEval_real]

theorem complexCenterA_real (r : ℝ) : complexCenterA (r:ℂ) = (centerA r:ℂ) := by
  unfold complexCenterA centerA
  push_cast
  rfl

theorem complexCenterArg_real (r : ℝ) : complexCenterArg (r:ℂ) = (centerArg r:ℂ) := by
  unfold complexCenterArg centerArg
  rw [complexCenterA_real]
  push_cast
  rfl

theorem centerArg_pos_interior {r : ℝ} (hr : r∈Ioo (0:ℝ) Real.pi) : 0<centerArg r := by
  have hA : 0<centerA r := by
    unfold centerA
    exact mul_pos hr.1 (sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<2*Real.pi)).2
        (by linarith [hr.2,Real.pi_pos])))
  unfold centerArg
  exact div_pos (mul_pos (by norm_num) hA) Real.pi_pos

theorem complexCenterZ_real {r : ℝ} (hr : r∈Ioo (0:ℝ) Real.pi) :
    complexCenterZ (r:ℂ) = (centerZ r:ℂ) := by
  unfold complexCenterZ centerZ
  rw [if_neg hr.1.ne',complexCenterArg_real,← Complex.ofReal_log (centerArg_pos_interior hr).le]
  push_cast
  rfl

theorem complexNewCenter_real {r : ℝ} (hr : r∈Ioo (0:ℝ) Real.pi) :
    complexNewCenter (r:ℂ) = (initialNewtonProfile r:ℂ) := by
  have hp : initialNewtonProfile r = newCenter r := by
    change clampedCandidate newCoefficients r + extendedPerturbation
      (weightedBanachEquiv (0:WeightedBanach)) r = newCenter r
    rw [show clampedCandidate newCoefficients r = newCenter r from
      clampedCandidate_matches newCoefficients (⟨r,⟨hr.1.le,hr.2.le⟩⟩ : PhaseInterval)]
    simp [extendedPerturbation,weightedBanachEquiv]
  unfold complexNewCenter
  rw [complexCenterA_real,complexCenterZ_real hr,complexCenterPolynomial_real,hp]
  unfold newCenter candidateProfile
  push_cast
  rfl

theorem complexChebEval_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℂ (complexChebEval n) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact analyticAt_const
  | one => exact analyticAt_id
  | more n h0 h1 => exact ((analyticAt_const.mul analyticAt_id).mul h1).sub h0

theorem complexCenterPolynomial_analytic (z : ℂ) : AnalyticAt ℂ complexCenterPolynomial z := by
  unfold complexCenterPolynomial
  apply Finset.analyticAt_sum
  intro n _
  have ha : AnalyticAt ℂ (fun x : ℂ => 2*x-1) z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact analyticAt_const.mul ((complexChebEval_analytic n (2*z-1)).comp (f := fun x : ℂ => 2*x-1) ha)

theorem complexNewCenter_analyticAt_ofRegular {z : ℂ}
    (ha : complexCenterArg z∈Complex.slitPlane) (hn : 1-Complex.log (complexCenterArg z)≠0) :
    AnalyticAt ℂ complexNewCenter z := by
  have hA : AnalyticAt ℂ complexCenterA z := by
    unfold complexCenterA
    simp only [div_eq_mul_inv]
    exact analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  have hArg : AnalyticAt ℂ complexCenterArg z := by
    unfold complexCenterArg
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.mul hA).mul analyticAt_const
  have hZ : AnalyticAt ℂ complexCenterZ z :=
    (analyticAt_const.sub ((analyticAt_clog ha).comp hArg)).inv hn
  exact hA.mul (analyticAt_const.sub (hZ.mul ((complexCenterPolynomial_analytic _).comp hZ)))

theorem complexNewCenter_real_analyticAt {r : ℝ} (hr : r∈Ioo (0:ℝ) Real.pi) :
    AnalyticAt ℂ complexNewCenter (r:ℂ) := by
  apply complexNewCenter_analyticAt_ofRegular
  · rw [complexCenterArg_real]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using centerArg_pos_interior hr))
  · rw [complexCenterArg_real,← Complex.ofReal_log (centerArg_pos_interior hr).le]
    have h := (centerZ_range hr.1 hr.2.le).1
    rw [show centerZ r = (1-Real.log (centerArg r))⁻¹ by simp [centerZ,hr.1.ne']] at h
    exact_mod_cast (inv_pos.mp h).ne'

#print axioms complexNewCenter_real
#print axioms complexNewCenter_real_analyticAt
end VortexM2
