import VortexM2.FiveBetween

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

theorem ordinary (hx : x ∈ Icc pitch Real.pi) (hz : z ∈ Icc 0 Real.pi) :
    finiteScore x z ≤ -1/16 := by
  have h (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 24) :
      finiteScore (node i) z ≤ -1/10 + 5*(pitch^2/8) :=
    interpolate (i := 0) (by decide) (by norm_num) (bound_z _)
      (by simpa [node] using hz) (fun j _ hj => grid i j hi hu hj)
  have he := interpolate (i := 1) (y := x) (by decide) (by norm_num) (bound_x z)
    (by simpa [node] using hx) h
  linarith only [he,pow_le_pow_left₀ pitch_pos.le pitch_upper 2]

theorem first_cell (hx : x ∈ Icc 0 pitch) (hz : z ∈ Icc 0 x) :
    finiteScore x z ≤ -x := by
  have h (j : ℕ) (hj : j ≤ 1) :
      finiteScore x (node j) ≤ -2*x+10*(x*pitch/2) := by
    have ha : finiteScore 0 (node j) ≤ 0 := by simpa only [node,Nat.cast_zero,zero_mul] using at_zero j hj
    have hb : finiteScore pitch (node j) ≤ 0-2*pitch := by
      have he := at_one j hj
      rw [show node 1 = pitch by simp [node]] at he
      linarith only [he,pitch_upper]
    have hh := tiny (by norm_num) (bound_x (node j)) hx ha hb
    linarith only [hh]
  have hl := h 0 (by decide)
  have hr := h 1 le_rfl
  rw [show node 0 = 0 by simp [node]] at hl
  rw [show node 1 = pitch by simp [node]] at hr
  have he := tiny (y := z) (c := 0) (by norm_num) (bound_z x) ⟨hz.1,hz.2.trans hx.2⟩
    hl (by simpa using hr)
  linarith only [he,mul_le_mul_of_nonneg_right hz.2 pitch_pos.le,
    mul_le_mul_of_nonneg_left pitch_upper hx.1,hx.1]

theorem checked : ScoreBound := by
  intro x hx z hz
  have h := score_le hz
  rcases le_total x pitch with h'|h'
  · have he : err x ≤ x/4 := min_le_right _ _
    linarith only [h,first_cell ⟨hx.1,h'⟩ hz,he]
  have he : err x ≤ 1/64 := min_le_left _ _
  linarith only [h,ordinary ⟨h',hx.2⟩ ⟨hz.1,hz.2.trans hx.2⟩,he]

theorem rectangles : Rectangles := boxes_of_score low_inputs high_inputs checked

theorem five : ∃ G Ω, CertifiedMfoldRightAnglePatch 5 G Ω ∧ 1/4 < Ω :=
  five_of_rectangles rectangles

#print axioms checked
#print axioms rectangles
#print axioms five

end
end VortexM2.Five
