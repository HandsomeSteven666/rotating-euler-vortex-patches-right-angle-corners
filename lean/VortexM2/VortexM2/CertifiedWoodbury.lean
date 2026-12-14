import VortexM2.ContinuousRows
import VortexM2.RoundedBudgets

namespace VortexM2.FiniteCert
open HatMesh
noncomputable section

private theorem inverse_of_defect (A B : Vec →L[ℝ] Vec)
    (h : ‖ContinuousLinearMap.id ℝ Vec - B.comp A‖ < 1) :
    ∃ U : Vec →L[ℝ] Vec, U.comp A = ContinuousLinearMap.id ℝ Vec ∧
      A.comp U = ContinuousLinearMap.id ℝ Vec := by
  obtain ⟨U,hu,_⟩ := banach_left_inverse_of_defect A B h
  have hi : U.comp A = ContinuousLinearMap.id ℝ Vec := hu
  have hl : Function.LeftInverse U A := fun x => DFunLike.congr_fun hi x
  have hs : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) hl.injective
  refine ⟨U,hi,ContinuousLinearMap.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  exact congrArg A (hl y)

variable {d : Data} {w : Array ℤ} {b : Caps} {qs : List Nat} {g : Grid d w}
  {T : Op} {e s z l S Z : ℝ}

def InverseBounds (p T V : Op) (S Z : ℝ) : Prop :=
  V.comp (ContinuousLinearMap.id ℝ WeightedBanach + p.comp T) =
      ContinuousLinearMap.id ℝ WeightedBanach ∧
  (ContinuousLinearMap.id ℝ WeightedBanach + p.comp T).comp V =
      ContinuousLinearMap.id ℝ WeightedBanach ∧
  ‖V‖ ≤ S ∧ ‖V.comp ((ContinuousLinearMap.id ℝ WeightedBanach - p).comp T)‖ ≤ Z

/-- The only analytic inputs are the three row estimates of Quadrature.
Finite injectivity supplies the right inverse before the Woodbury step. -/
theorem Quadrature.woodbury (q : Quadrature g T) (h : Checked d b qs)
    (r : RealBounds d e s z l) (budget : RowBudget e s z l S Z)
    (hl : 3/10 ≤ l) (hs : 0 ≤ S) (hz : 0 ≤ Z) :
    ∃ V : Op, InverseBounds g.mesh.P T V S Z := by
  let L := g.mesh.eval.comp T
  let A := ContinuousLinearMap.id ℝ Vec + L.comp g.mesh.J
  let E := ContinuousLinearMap.id ℝ Vec - (applyR d).comp A
  obtain ⟨he,he1,hS,hZ⟩ := budget
  have hd : ‖E‖ ≤ e := q.defect h r he
  obtain ⟨U,hu,hu'⟩ := inverse_of_defect A (applyR d) (hd.trans_lt he1)
  let V := ContinuousLinearMap.id ℝ WeightedBanach - g.mesh.J.comp (U.comp L)
  have htwo := finiteRank_woodbury g.mesh.J L U hu hu'
  have rel (x : Vec) : U x - applyR d x = E (U x) := by
    have hu₀ : A (U x) = x := DFunLike.congr_fun hu' x
    change _ = U x - applyR d (A (U x))
    rw [hu₀]
  have hj (x : Vec) : ‖g.mesh.J x‖ ≤ ‖x‖ := g.mesh.function_bound x
  refine ⟨V,htwo.1,htwo.2,?_,?_⟩
  · apply V.opNorm_le_bound hs
    intro f
    have hw := (neumann_moment (rel (L f)) hd he1 (q.mass h r f)).1
    change ‖f - g.mesh.J (U (L f))‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((hj _).trans hw)).trans ?_)
    calc
      ‖f‖ + s * ‖f‖ / (1-e) = (1+s/(1-e))*‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ hz
    intro f
    let y := remainder g T f
    let u := applyR d (L y)
    let x := U (L y)
    have hw : ‖x-u‖ ≤ e * (z*‖f‖)/(1-e) :=
      (neumann_moment (rel (L y)) hd he1 (q.moment_norm h r f)).2
    have hloc : ‖y - g.mesh.J u‖ ≤ l * ‖f‖ := q.local_error h r hl f
    change ‖y - g.mesh.J x‖ ≤ _
    have iden : y - g.mesh.J x = (y - g.mesh.J u) - g.mesh.J (x-u) := by
      rw [map_sub]; abel
    rw [iden]
    refine (norm_sub_le _ _).trans ((add_le_add hloc ((hj _).trans hw)).trans ?_)
    calc
      l * ‖f‖ + e * (z*‖f‖)/(1-e) = (l + e*z/(1-e))*‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ (norm_nonneg _)

theorem M2.woodbury (q : Quadrature M2.mesh_ok T) :
    ∃ V : Op, InverseBounds M2.mesh_ok.mesh.P T V (43/2) (107/125) :=
  q.woodbury M2.checked M2.real m2_rounded_row_budget (by norm_num) (by norm_num) (by norm_num)

theorem M3.woodbury (q : Quadrature M3.mesh_ok T) :
    ∃ V : Op, InverseBounds M3.mesh_ok.mesh.P T V (464/100) (771/1000) :=
  q.woodbury M3.checked M3.real m3_rounded_row_budget (by norm_num) (by norm_num) (by norm_num)

theorem M4.woodbury (q : Quadrature M4.mesh_ok T) :
    ∃ V : Op, InverseBounds M4.mesh_ok.mesh.P T V (415/100) (716/1000) :=
  q.woodbury M4.checked M4.real m4_rounded_row_budget (by norm_num) (by norm_num) (by norm_num)

#print axioms Quadrature.woodbury
#print axioms M2.woodbury
#print axioms M3.woodbury
#print axioms M4.woodbury
end
end VortexM2.FiniteCert
