import VortexM2.HatCoordinate
import VortexM2.WeightedBanach
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

open Set
namespace VortexM2.HatMesh
noncomputable section

abbrev Vec := Fin 128 → ℝ

/-- The pinned node at the origin has value zero. -/
def sample (a : Vec) : ℕ → ℝ
  | 0 => 0
  | j+1 => if hj : j < 128 then a ⟨j,hj⟩ else 0

theorem sample_bound (a : Vec) (i : ℕ) : |sample a i| ≤ ‖a‖ := by
  cases i with
  | zero => simp [sample]
  | succ i =>
    by_cases hi : i < 128
    · rw [sample,dif_pos hi,← Real.norm_eq_abs]
      exact norm_le_pi_norm a _
    · simp [sample,hi]

variable (g : HatMesh)

def ramp (i : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x - g.knot i) / (g.knot (i+1) - g.knot i)))

theorem ramp_zero {i : ℕ} (hi : i < 128) {x : ℝ} (h : x ≤ g.knot i) :
    g.ramp i x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (g.inc i hi).le)))

theorem ramp_one {i : ℕ} (hi : i < 128) {x : ℝ} (h : g.knot (i+1) ≤ x) :
    g.ramp i x = 1 := by
  rw [ramp,min_eq_left ((one_le_div (sub_pos.mpr (g.inc i hi))).mpr
    (sub_le_sub_right h _)), max_eq_right zero_le_one]

theorem ramp_range (i : ℕ) (x : ℝ) : g.ramp i x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def spline (a : Vec) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 128, g.ramp i x * (sample a (i+1) - sample a i)

theorem affine (a : Vec) {i : ℕ} (hi : i < 128) {x : ℝ}
    (hx : x ∈ Icc (g.knot i) (g.knot (i+1))) :
    g.spline a x = (1 - g.ramp i x) * sample a i + g.ramp i x * sample a (i+1) := by
  let f (k : ℕ) := g.ramp k x * (sample a (k+1) - sample a k)
  have hz : ∑ k ∈ Finset.Ico (i+1) 128, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    dsimp only [f]
    rw [g.ramp_zero h₂ (hx.2.trans (g.mono h₁ h₂.le)),zero_mul]
  have hp : ∑ k ∈ Finset.range i, f k = sample a i := by
    have hr := Finset.sum_range_sub (sample a) i
    rw [show sample a 0 = 0 from rfl, sub_zero] at hr
    refine Eq.trans ?_ hr
    apply Finset.sum_congr rfl
    intro k hk
    have hki := Finset.mem_range.mp hk
    dsimp only [f]
    rw [g.ramp_one (hki.trans hi) ((g.mono hki hi.le).trans hx.1),one_mul]
  change ∑ k ∈ Finset.range 128, f k = _
  rw [← Finset.sum_range_add_sum_Ico f (show i+1 ≤ 128 from hi),hz,add_zero,
    Finset.sum_range_succ,hp]
  dsimp only [f]
  ring

theorem spline_zero (a : Vec) : g.spline a 0 = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [g.ramp_zero h (g.start.symm.le.trans (g.mono (Nat.zero_le k) h.le)),zero_mul]

theorem affine_bound {u a b M : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |(1-u)*a + u*b| ≤ M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)).trans_eq (by ring)

def function (a : Vec) : WeightedBanach := by
  refine ⟨⟨fun d => g.spline a (hatCoord d), ?_⟩, ?_⟩
  · have hc : Continuous (fun x => g.spline a x) := by
      unfold spline ramp
      exact continuous_finset_sum _ fun _ _ =>
        (continuous_const.max (continuous_const.min
          ((continuous_id.sub continuous_const).div_const _))).mul continuous_const
    exact hc.comp hatCoord_continuous.restrict
  · change g.spline a (hatCoord 0) = 0
    rw [hatCoord_zero,g.spline_zero]

theorem function_bound (a : Vec) : ‖g.function a‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le (g.function a).1 (norm_nonneg a)).mpr
  intro d
  obtain ⟨k,hk,hx⟩ := g.cover d
  change ‖g.spline a (hatCoord d)‖ ≤ _
  rw [Real.norm_eq_abs,g.affine a hk hx]
  exact affine_bound (g.ramp_range _ _) (sample_bound a _) (sample_bound a _)

def J : Vec →L[ℝ] WeightedBanach := by
  let A : Vec →ₗ[ℝ] WeightedBanach :=
    { toFun := g.function
      map_add' := by
        intro a b
        have add (i : ℕ) : sample (a+b) i = sample a i + sample b i := by
          cases i with
          | zero => simp [sample]
          | succ i => by_cases h : i < 128 <;> simp [sample,h]
        ext d
        change g.spline (a+b) (hatCoord d) = g.spline a (hatCoord d) + g.spline b (hatCoord d)
        rw [spline,spline,spline,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add,add]; ring
      map_smul' := by
        intro c a
        have mul (i : ℕ) : sample (c • a) i = c * sample a i := by
          cases i with
          | zero => simp [sample]
          | succ i => by_cases h : i < 128 <;> simp [sample,h]
        ext d
        change g.spline (c • a) (hatCoord d) = c * g.spline a (hatCoord d)
        rw [spline,spline,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul,mul]; ring }
  exact A.mkContinuous 1 (fun x => by rw [one_mul]; exact g.function_bound x)

def eval : WeightedBanach →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousMap.evalCLM ℝ (g.point i)).comp weightedSubspace.subtypeL

theorem eval_J (a : Vec) : g.eval (g.J a) = a := by
  funext i
  change g.spline a (hatCoord (g.point i)) = a i
  rw [g.at_point, g.affine a i.isLt ⟨(g.inc _ i.isLt).le,le_rfl⟩,
    g.ramp_one i.isLt le_rfl,sub_self,zero_mul,zero_add,one_mul,sample,dif_pos i.isLt]

def P : WeightedBanach →L[ℝ] WeightedBanach := g.J.comp g.eval

theorem projection : g.P.comp g.P = g.P := by
  apply ContinuousLinearMap.ext
  intro f
  change g.J (g.eval (g.J (g.eval f))) = _
  rw [g.eval_J]; rfl

#print axioms projection
#print axioms function_bound
end
end VortexM2.HatMesh
