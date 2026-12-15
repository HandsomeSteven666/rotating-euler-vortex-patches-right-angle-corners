import VortexM2.RankError
import VortexM2.RankJoint

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

variable {B : ℝ}

def Test (R : Rows) (S Z : ℝ) : Prop :=
  ∃ (r : ℕ) (p : Factors r), Mass p.kernel (S-1) ∧ Mass (p.error R) Z

theorem Test.approx (h : Test R S Z) (hj : Joint R) (hr : Valid R) (hb : Mass R B)
    (he : ∀ f x, (T f).1 x = pair (R x) f) : Approx T S Z := by
  obtain ⟨r,p,hs,hz⟩ := h
  refine ⟨r,p.U,p.W,?_,?_⟩
  · have hid : ‖identity‖ ≤ 1 := by
      apply identity.opNorm_le_bound zero_le_one
      intro f
      rw [one_mul]
      exact le_rfl
    refine (norm_add_le identity (p.U.comp p.W)).trans ?_
    exact (add_le_add hid (hs.op p.valid p.row)).trans_eq (by ring)
  have hd := hz.op (p.error_int hj hr hb) (p.error_row hj hr hb he)
  let A : Op := identity - (identity + p.U.comp p.W).comp (identity + T)
  exact (norm_neg A).symm.trans_le hd

#print axioms Test.approx

end
end VortexM2.Rank
