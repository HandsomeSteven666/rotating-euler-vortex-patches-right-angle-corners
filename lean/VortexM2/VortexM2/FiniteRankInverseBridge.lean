import VortexM2.SourceOperator
import Mathlib.Analysis.Normed.Ring.Units
open Set Filter MeasureTheory
open scoped Topology
namespace VortexM2

theorem banach_left_inverse_of_defect {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (Q R₀ : R) (hδ : ‖1-R₀*Q‖<1) :
    ∃ B : R, B*Q=1 ∧ ‖B‖≤(‖(1:R)‖/(1-‖1-R₀*Q‖))*‖R₀‖ := by
  let T := 1-R₀*Q
  let U := Units.oneSub T hδ
  let V : R := ↑(U⁻¹)
  have hU : (U:R)=R₀*Q := by
    rw [show (U:R)=1-T from Units.val_oneSub _ _]
    exact sub_sub_cancel _ _
  have hV : V*(R₀*Q)=1 := by
    rw [←hU]
    exact Units.inv_mul U
  have hVt : V=1+V*T := by
    have h : V*(1-T)=1 := by
      rw [show 1-T=R₀*Q by exact sub_sub_cancel _ _]
      exact hV
    rw [mul_sub,mul_one] at h
    exact sub_eq_iff_eq_add.mp h
  have hn : ‖V‖≤‖(1:R)‖+‖V‖*‖T‖ := by
    conv_lhs => rw [hVt]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
  have ht : 0<1-‖T‖ := sub_pos.mpr hδ
  have hnb : ‖V‖≤‖(1:R)‖/(1-‖T‖) := (le_div_iff₀ ht).mpr (by linarith)
  refine ⟨V*R₀,by rw [mul_assoc,hV],?_⟩
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))

theorem finiteRank_woodbury {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] X) (T : X →L[ℝ] Y) (U : Y →L[ℝ] Y)
    (hu : U.comp (ContinuousLinearMap.id ℝ Y+T.comp P)=ContinuousLinearMap.id ℝ Y)
    (hu' : (ContinuousLinearMap.id ℝ Y+T.comp P).comp U=ContinuousLinearMap.id ℝ Y) :
    let V := ContinuousLinearMap.id ℝ X-P.comp (U.comp T)
    let S := ContinuousLinearMap.id ℝ X+P.comp T
    V.comp S=ContinuousLinearMap.id ℝ X ∧ S.comp V=ContinuousLinearMap.id ℝ X := by
  dsimp only
  constructor
  · ext x
    have h := congrArg (fun f : Y →L[ℝ] Y => f (T x)) hu
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,map_add] at h ⊢
    have hh := congrArg (fun y : Y => P y) h
    simp only [map_add] at hh
    change (x-P (U (T x)))+(P (T x)-P (U (T (P (T x)))))=x
    calc
      _ = x+(P (T x)-(P (U (T x))+P (U (T (P (T x)))))) := by abel
      _ = _ := by rw [hh,sub_self,add_zero]
  · ext x
    have h := congrArg (fun f : Y →L[ℝ] Y => f (T x)) hu'
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,map_add] at h ⊢
    have hh := congrArg (fun y : Y => P y) h
    simp only [map_add] at hh
    change (x-P (U (T x)))+P (T (x-P (U (T x))))=x
    simp only [map_sub]
    rw [←hh]
    abel

#print axioms banach_left_inverse_of_defect
#print axioms finiteRank_woodbury
end VortexM2
