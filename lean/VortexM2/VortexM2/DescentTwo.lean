import VortexM2.DescentPatch
import VortexM2.GramTwoCap

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

open Rank Scalar Gram

theorem two (h : Ceiling.Exterior) (hr : Dozen.Trace) (hb : Dozen.Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  let a := multiplier h
  let M := V Dozen.correction
  have he : ∀ f x, (m2T a f).1 x = pair (Dozen.R x) f :=
    fun f x => (Slice.raw_eq a f x).trans (raw_two x f)
  have hz : ‖identity - M.comp (identity + m2T a)‖ ≤ 107/125 :=
    defect Dozen.correction (joint_physical 2 (clampedCandidate_continuous oldCoefficients).measurable)
      old_valid he (Dozen.error_bound a hb)
  have hv : Function.Injective M :=
    inject Dozen.correction.U Dozen.correction.W (onto (hz.trans_lt (by norm_num)))
  let A := M.comp (E2 a)
  obtain ⟨hD,hE,_,h0⟩ := oldCenter_diag_factorization
    (show (0:ℝ)<57/2500 by norm_num) (fun x => (m2_multiplier_interval a x).1)
  have hinj : Function.Injective A := by
    intro x y hxy
    have hx : E2 a x = E2 a y := hv hxy
    exact (DFunLike.congr_fun hE x).symm.trans
      ((congrArg oldCenter_diagOp hx).trans (DFunLike.congr_fun hE y))
  have hcap : ‖A‖ ≤ preconditionerCap := cap_two a
  refine patch hinj hcap (Dozen.trace_iff.mp hr) ?_
  have hf : oldCenter_principalDerivative = oldCenter_diagOp.comp (identity + m2T a) := by
    unfold oldCenter_derivative at h0
    exact sub_left_inj.mp h0
  have hh : (E2 a).comp oldCenter_principalDerivative = identity + m2T a := by
    rw [hf,← ContinuousLinearMap.comp_assoc]
    have hi : (E2 a).comp oldCenter_diagOp = identity := hD
    rw [hi]
    rfl
  change ‖identity - (M.comp (E2 a)).comp oldCenter_principalDerivative‖ ≤ 107/125
  rw [ContinuousLinearMap.comp_assoc,hh]
  exact hz

#print axioms two

end
end VortexM2.Descent
