import VortexM2.CertifiedWoodbury

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}

abbrev identity : Op := ContinuousLinearMap.id ℝ WeightedBanach
abbrev Coord (r : ℕ) := Fin r → ℝ

/-- A direct approximate inverse. No matrix identities are part of the certificate. -/
def Approx (T : Op) (S Z : ℝ) : Prop :=
  ∃ (r : ℕ) (U : Coord r →L[ℝ] WeightedBanach) (W : WeightedBanach →L[ℝ] Coord r),
    ‖identity + U.comp W‖ ≤ S ∧
    ‖identity - (identity + U.comp W).comp (identity + T)‖ ≤ Z

theorem onto (h : ‖identity - V.comp (identity+T)‖ < 1) : Function.Surjective V := by
  let R := 1 - V*(1+T)
  have hr : ‖R‖ < 1 := h
  let Q := Units.oneSub R hr
  have hq : (Q:Op) = V * (1+T) := by
    rw [show (Q:Op) = 1-R from Units.val_oneSub _ _]
    exact sub_sub_cancel (1:Op) (V*(1+T))
  have hinv : V * (1+T) * (↑(Q⁻¹):Op) = 1 := by rw [← hq]; exact Q.mul_inv
  intro x
  exact ⟨(identity+T) ((↑(Q⁻¹):Op) x),DFunLike.congr_fun hinv x⟩

theorem inject {r : ℕ} (U : Coord r →L[ℝ] WeightedBanach) (W : WeightedBanach →L[ℝ] Coord r)
    (h : Function.Surjective (identity + U.comp W)) :
    Function.Injective (identity + U.comp W) := by
  let D := ContinuousLinearMap.id ℝ (Coord r) + W.comp U
  have hs : Function.Surjective D := by
    intro y
    obtain ⟨x,hx⟩ := h (U y)
    change x + U (W x) = U y at hx
    refine ⟨y-W x,?_⟩
    change y-W x + W (U (y-W x)) = y
    rw [map_sub,← hx,add_sub_cancel_right,sub_add_cancel]
  have hi : Function.Injective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mpr hs
  intro x y he
  change x + U (W x) = y + U (W y) at he
  have hh : W x = W y := by
    apply hi
    change W x + W (U (W x)) = W y + W (U (W y))
    rw [← map_add,← map_add,he]
  rw [hh] at he
  exact add_right_cancel he

theorem Approx.direct (h : Approx T S Z) (hz : Z < 1) :
    ∃ V : Op, Function.Injective V ∧ ‖V‖ ≤ S ∧ ‖identity - V.comp (identity+T)‖ ≤ Z := by
  obtain ⟨r,U,W,hs,he⟩ := h
  exact ⟨_,inject U W (onto (he.trans_lt hz)),hs,he⟩

end
end VortexM2.Rank
