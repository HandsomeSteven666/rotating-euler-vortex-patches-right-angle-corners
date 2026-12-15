import VortexM2.RankLeft

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}

theorem lifted_onto (hv : Function.Injective V) (h : ‖identity - V.comp (identity+T)‖ < 1) :
    Function.Surjective (identity+T) := by
  have hh : ‖identity - (V.comp (identity+T)).comp (identity+(0:Op))‖ < 1 := by
    have he : identity+(0:Op) = identity := by ext; simp [identity]
    rw [he];exact h
  intro x
  obtain ⟨y,hy⟩ := onto hh (V x)
  exact ⟨y,hv hy⟩

theorem Approx.inverse (h : Approx T S Z) (hz : Z < 1) {K : ℝ} (hk : S ≤ K*(1-Z)) :
    ∃ B : Op, InverseBounds identity T B K 0 := by
  obtain ⟨V,hv,hs,he⟩ := h.direct hz
  have h₀ : ‖(1:Op)‖ ≤ 1 :=
    identity.opNorm_le_bound zero_le_one (fun x => by simp [identity])
  have hw : ‖(1:Op) - V*(1+T)‖ ≤ Z := he
  obtain ⟨B,hB,hn⟩ := banach_left_inverse_of_defect ((1:Op)+T) V (hw.trans_lt hz)
  have hleft : B.comp (identity+T) = identity := hB
  have hright : (identity+T).comp B = identity := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := lifted_onto hv (he.trans_lt hz) x
    exact congrArg (identity+T) (DFunLike.congr_fun hleft y)
  refine ⟨B,hleft,hright,hn.trans ?_,?_⟩
  · have hpos := sub_pos.mpr hz
    have hh := div_le_div₀ zero_le_one h₀ hpos (sub_le_sub_left hw 1)
    refine (mul_le_mul hh hs (norm_nonneg V) (one_div_nonneg.mpr hpos.le)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hpos).mpr hk
  · simp [identity]
    have hn' : B.comp T - B.comp T = (0:Op) := by ext;simp
    rw [hn']
    exact (0:Op).opNorm_le_bound le_rfl (fun x => by simp)

end
end VortexM2.Rank
