import VortexM2.MeshSlope

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def verticalCost (y : ℝ) := 7/5625 + fourSum (amplitude factor) (amplitude factor) y

theorem verticalCost_le : Integrable verticalCost (heightMeasure roof) ∧
    (∫ y, verticalCost y ∂heightMeasure roof) ≤ 16/1000 := by
  have h (d l u : ℝ) (hs : Five.Side l u d) :
      (∫ y in l..u, amplitude factor d y) ≤ 21/10000 :=
    (amp_le hs (fun i => by unfold factor;positivity)).trans coeff_sum
  obtain ⟨hi,hu⟩ := fourSum_le (amp_cont factor) (amp_cont factor) h h
  have hj := cont_int (continuous_const (y := (7:ℝ)/5625))
  refine ⟨hj.add hi,?_⟩
  unfold verticalCost
  rw [integral_add hj hi]
  apply (add_le_add le_rfl hu).trans
  rw [heightMeasure,← intervalIntegral.integral_of_le (by norm_num [roof] : 0 ≤ roof),
    intervalIntegral.integral_const,smul_eq_mul]
  norm_num [roof]

theorem height_error (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (hs : segment l u) (hr : r ∈ Icc 0 Real.pi) (a b : ℝ) :
    weight 4 y * score a b y r ≤
      mix t (weight 4 l * score a b l r) (weight 4 u * score a b u r) + verticalCost y := by
  have h₀ := (abs_le.mp (slope_chord ht hg hy hs)).2
  have hlin := (mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ 2*(Real.pi-r) from mul_nonneg two_pos.le (sub_nonneg.mpr hr.2))).trans
    (show 2*(Real.pi-r)*(1/5625) ≤ 7/5625 by linarith only [hr.1,Real.pi_lt_d2])
  have ha := (abs_le.mp (wave_error (d := low) ht hg hy ⟨hs.1,hs.2.1,hs.2.2.2.1⟩ a r)).2
  have hb := (abs_le.mp (wave_error (d := high) ht hg hy ⟨hs.1,hs.2.1,hs.2.2.2.2⟩ b r)).2
  have hM := (abs_le.mp (wave_error (d := roof) ht hg hy
    ⟨hs.1,hs.2.1,Or.inl hs.2.2.1⟩ Real.pi r)).1
  have hz := (abs_le.mp (wave_error (d := 0) ht hg hy ⟨hs.1,hs.2.1,Or.inr hs.1⟩ 0 r)).1
  unfold verticalCost fourSum score
  unfold slope at hlin
  unfold mix at ha hb hM hz hlin ⊢
  linear_combination hlin + ha + hb + hM + hz

end
end VortexM2.Mesh
