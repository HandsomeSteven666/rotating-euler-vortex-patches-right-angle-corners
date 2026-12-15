import VortexM2.MarginTwoCap
import VortexM2.DescentPatch

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

theorem two (h : Floor2) (hr : Dozen.Trace) (hb : Dozen.Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  let M := Gram.V Dozen.correction
  have hz : ‖identity - M.comp (identity + T2 h)‖ ≤ 107/125 :=
    defect Dozen.correction Dozen.ratio (regular2 h)
      (clampedCandidate_continuous oldCoefficients).measurable old_valid
      (fun _ _ => rfl) (fun i _ hs => Dozen.scale_int i hs) (eval_two h)
      (by norm_num) (fun x hp => hb x ⟨hp,x.2.2⟩)
  have hv : Function.Injective M :=
    inject Dozen.correction.U Dozen.correction.W (onto (hz.trans_lt (by norm_num)))
  let A := M.comp (E2 h)
  obtain ⟨hD,hE,_,h0⟩ := oldCenter_diag_factorization
    (show (0:ℝ)<1/128 by norm_num) (lower2 h)
  have hinj : Function.Injective A := by
    intro x y hxy
    have hx : E2 h x = E2 h y := hv hxy
    exact (DFunLike.congr_fun hE x).symm.trans
      ((congrArg oldCenter_diagOp hx).trans (DFunLike.congr_fun hE y))
  have hcap : ‖A‖ ≤ preconditionerCap := cap_two h
  refine Descent.patch hinj hcap (Dozen.trace_iff.mp hr) ?_
  have hf : oldCenter_principalDerivative = oldCenter_diagOp.comp (identity + T2 h) := by
    unfold oldCenter_derivative at h0
    exact sub_left_inj.mp h0
  have hh : (E2 h).comp oldCenter_principalDerivative = identity + T2 h := by
    rw [hf,← ContinuousLinearMap.comp_assoc]
    have hi : (E2 h).comp oldCenter_diagOp = identity := hD
    rw [hi]
    rfl
  change ‖identity - (M.comp (E2 h)).comp oldCenter_principalDerivative‖ ≤ 107/125
  rw [ContinuousLinearMap.comp_assoc,hh]
  exact hz

#print axioms two

end
end VortexM2.Margin
