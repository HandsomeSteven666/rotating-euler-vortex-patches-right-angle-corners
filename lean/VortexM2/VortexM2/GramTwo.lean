import VortexM2.GramTwoCap

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

theorem two (h : Ceiling.Exterior) (hr : Dozen.Trace) (hc : Dozen.Cost) (hb : Dozen.Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  let a := multiplier h
  let M := V Dozen.correction
  have he : ∀ f x, (m2T a f).1 x = pair (Dozen.R x) f :=
    fun f x => (Slice.raw_eq a f x).trans (raw_two x f)
  have ht := (Dozen.recover a hc hb).op old_valid he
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
  have hy := Dozen.trace_iff.mp hr
  obtain ⟨_,hm,hd⟩ := m2_backward_residual_recovery (principal_cap a ht) hy
  have hh : ‖newtonDerivative A oldCenter_derivative‖ ≤ 85601/100000 := by
    rw [h0]
    exact corrected hD hz hcap hm
  obtain ⟨x,_,hx⟩ := actualClosure_of_baseline_operator_caps A oldCenter_derivative hinj
    hcap hh hy (m2_oldCenter_derivative_modulus hd)
  exact ⟨_,_,m2_geometry_aligned_to_mfold hx⟩

#print axioms two

end
end VortexM2.Gram
