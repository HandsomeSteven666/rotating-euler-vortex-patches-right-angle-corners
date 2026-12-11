import VortexM2.PolarStreamC1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace VortexM2
open Filter
open scoped Topology

set_option linter.unnecessarySeqFocus false in
noncomputable def triangularCLE (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv := {
    toFun := fun p => (p.1,a*p.1+b*p.2)
    invFun := fun p => (p.1,(p.2-a*p.1)/b)
    map_add' := by intro p q; ext <;> simp <;> ring
    map_smul' := by intro r p; ext <;> simp <;> ring
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      · dsimp; field_simp
    right_inv := by
      intro p
      apply Prod.ext
      · rfl
      · dsimp; field_simp }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem linearRow_eq (D : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    D p = D (1,0)*p.1+D (0,1)*p.2 := by
  have hp : p = p.1 • ((1:ℝ),0) + p.2 • ((0:ℝ),1) := by ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem scalarZeroGraph_contDiffAt {H : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {d : ℝ}
    (hH : ContDiffAt ℝ 1 H (d,G d)) (hG : ContinuousAt G d)
    (hZ : ∀ᶠ e : ℝ in 𝓝 d, H (e,G e) = 0)
    (hvert : fderiv ℝ H (d,G d) (0,1) ≠ 0) : ContDiffAt ℝ 1 G d := by
  let p := (d,G d)
  let F := fun q : ℝ × ℝ => (q.1,H q)
  let D := fderiv ℝ H p
  let L := triangularCLE (D (1,0)) (D (0,1)) hvert
  have hF : ContDiffAt ℝ 1 F p := contDiff_fst.contDiffAt.prodMk hH
  have hder : HasFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    have hH' : HasFDerivAt H D p := (hH.differentiableAt (by norm_num)).hasFDerivAt
    have hP := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=p) |>.prodMk hH'
    convert hP using 1
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · exact (linearRow_eq D q).symm
  have hp0 : H p = 0 := hZ.self_of_nhds
  let I := hF.localInverse hder (by norm_num)
  have hI : ContDiffAt ℝ 1 I (d,0) := by
    have h := hF.to_localInverse hder (by norm_num)
    change ContDiffAt ℝ 1 I (d,H p) at h
    rwa [hp0] at h
  have hcomp : ContDiffAt ℝ 1 (fun e : ℝ => (I (e,0)).2) d :=
    contDiff_snd.contDiffAt.comp d (hI.comp d (contDiff_id.contDiffAt.prodMk contDiff_const.contDiffAt))
  apply hcomp.congr_of_eventuallyEq
  have hback := (hF.hasStrictFDerivAt' hder (by norm_num)).eventually_left_inverse
  have hpair : ContinuousAt (fun e : ℝ => (e,G e)) d := continuousAt_id.prodMk hG
  filter_upwards [hZ, hpair.tendsto.eventually hback] with e he hfback
  symm
  change (I (e,0)).2 = G e
  have hh : F (e,G e) = (e,0) := by simp [F,he]
  rw [← hh]
  exact congrArg Prod.snd hfback

#print axioms scalarZeroGraph_contDiffAt
end VortexM2
