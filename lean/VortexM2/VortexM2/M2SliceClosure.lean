import VortexM2.SliceCover
import VortexM2.M2LocalClosure
import VortexM2.AllMGe2StrictAlignment

/-! Explicit remaining estimates for the original operator. This theorem is
conditional. The finite data are not postulated to bound any integral. -/
namespace VortexM2.Slice
open Set FiniteCert HatMesh
noncomputable section

def unitVec (j : Idx) : Vec := fun k => if j = k then 1 else 0

private theorem expand (a : Vec) : ∑ k : Idx, a k • unitVec k = a := by
  ext i
  simp [Finset.sum_apply,unitVec]

theorem matrix_of_entries (L : Vec →L[ℝ] Vec)
    (h : ∀ i, (∑ k : Idx, |L (unitVec k) i - C M2.d i k|) ≤ rad M2.d i)
    (a : Vec) : Encloses M2.d (L a) a (rad M2.d) ‖a‖ := by
  intro i
  have he : L a i - mv (C M2.d) a i =
      ∑ k, (L (unitVec k) i - C M2.d i k) * a k := by
    have hx : L a = ∑ k : Idx, a k • L (unitVec k) := by
      conv_lhs => rw [← expand a]
      simp only [map_sum,map_smul]
    rw [hx,Finset.sum_apply,mv,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply,smul_eq_mul,sub_mul,mul_comm (a k)]
  rw [he]
  exact (sum_bound_const _ a ‖a‖ (fun k => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a k)).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

/-- Division is the total real inverse here. Positivity for the operator
construction will be proved from all the individual slice bounds. -/
def raw (f : WeightedBanach) (x : PhaseInterval) : ℝ :=
  -(oldCenter_multiplierMap x)⁻¹ *
    continuousSourceRow (clampedCandidate oldCoefficients) (sourceDirection f) x

def values (f : WeightedBanach) : Vec := fun i => raw f (mesh.point i)

/-- An analytic estimate on one decoded interval. -/
def Local (k a v : ℕ) : Prop :=
  ∀ x : PhaseInterval, Within k a v x →
    |oldCenter_multiplierMap x| ∈ Icc ((lo v:ℝ)/10^6) ((hi v:ℝ)/10^6) ∧
    ∀ f : WeightedBanach, |raw f x - (mesh.J (values f)).1 x| ≤ (tau v:ℝ)/10^6 * ‖f‖

structure RowInputs : Prop where
  slices : ∀ k < 128, ∀ a v, InBlock k a v → Local k a v
  entries : ∀ i, (∑ k : Idx, |values (mesh.J (unitVec k)) i - C M2.d i k|) ≤ rad M2.d i
  density : ∀ f, Encloses M2.d (values f) (avg M2.mesh_ok f) (delta M2.d) ‖f‖

theorem RowInputs.multiplier (h : RowInputs) : oldMultiplierAbs := by
  intro d hd
  let x : PhaseInterval := ⟨d, hd.1.le,hd.2⟩
  obtain ⟨k,hk,hx⟩ := mesh.cover x
  obtain ⟨a,v,hm,hw,_,hl,hu⟩ := cover hk x hx
  have hb := (h.slices k hk a v hm x hw).1
  have ht : |oldCenter_multiplierMap x| ∈ Icc (57/2500:ℝ) (2/5) :=
    ⟨hl.trans hb.1,hb.2.trans hu⟩
  change |continuousNormalizedMultiplier (clampedCandidate oldCoefficients) d| ∈ _ at ht
  rwa [continuousNormalizedMultiplier,if_neg hd.1.ne'] at ht

theorem raw_eq (h : oldMultiplierAbs) (f : WeightedBanach) (x : PhaseInterval) :
    (m2T h f).1 x = raw f x := by
  change -(oldCenter_multiplierMap x)⁻¹ * (oldCenter_sourceGraphOperator f).1 x = _
  rw [oldCenter_sourceGraphOperator_apply,raw]

theorem values_eq (h : oldMultiplierAbs) (f : WeightedBanach) :
    mesh.eval (m2T h f) = values f := funext fun i => raw_eq h f (mesh.point i)

theorem RowInputs.rows (h : RowInputs) : Quadrature M2.mesh_ok (m2T h.multiplier) := by
  let T := m2T h.multiplier
  constructor
  · let L := (mesh.eval.comp T).comp mesh.J
    apply matrix_of_entries L
    intro i
    have he (k : Idx) : L (unitVec k) = values (mesh.J (unitVec k)) :=
      values_eq h.multiplier _
    simp_rw [he]
    exact h.entries i
  · intro f
    change Encloses _ (mesh.eval (m2T h.multiplier f)) _ _ _
    rw [values_eq]
    exact h.density f
  · intro f k hk x hx
    obtain ⟨a,v,hm,hw,ht,_⟩ := cover hk x hx
    change |(m2T h.multiplier f).1 x - (mesh.J (mesh.eval (m2T h.multiplier f))).1 x| ≤ _
    rw [raw_eq,values_eq]
    exact ((h.slices k hk a v hm x hw).2 f).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem inputs (h : RowInputs) (t : RegularTraceInputs) (e : M2Tail.Estimates) :
    M2AnalyticInputs := ⟨h.multiplier,h.rows,t,e⟩

theorem m2_strict_of_local_estimates (h : RowInputs) (t : RegularTraceInputs) (e : M2Tail.Estimates) :
    ∃ (G : ℝ → ℝ) (Ω : ℝ), CertifiedMfoldRightAnglePatch 2 G Ω := by
  obtain ⟨c⟩ := m2_continuum_of_inputs (inputs h t e)
  exact m2_strict_original_problem c

#print axioms matrix_of_entries
#print axioms RowInputs.rows
#print axioms m2_strict_of_local_estimates
end
end VortexM2.Slice
