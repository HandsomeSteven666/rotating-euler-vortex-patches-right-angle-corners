import VortexM2.SlateSeeds

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem rotate (n i : ℕ) (hi : i < 96) (he : i/2 = n) :
    |Five.scale*Real.sin (node i) - sineInt i| ≤ Five.budget (n+2) ∧
    |Five.scale*Real.cos (node i) - sineInt (i+24)| ≤ Five.budget (n+2) := by
  induction n generalizing i with
  | zero => exact seed i (by omega)
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    obtain ⟨hs,hc⟩ := ih j (by omega) (by omega)
    obtain ⟨ha,hb⟩ := Five.step_bounds (sine_step j (by omega))
    have hz : node (j+2) = node j + Five.pitch := by
      unfold node pitch Five.pitch;push_cast;ring
    rw [hz,show n.succ+2 = n+2+1 by omega,← Five.budget_step,Real.sin_add,Real.cos_add]
    refine ⟨Five.combine (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hs hc ha,?_⟩
    rw [sub_eq_add_neg (_*Real.cos Five.pitch),← neg_mul]
    have hn : |Five.scale * -Real.sin (node j) - (-(sineInt j:ℝ))| ≤ Five.budget (n+2) := by
      rw [mul_neg,neg_sub_neg,abs_sub_comm]
      exact hs
    apply Five.combine (Real.abs_cos_le_one _) _ hc hn
    · rwa [neg_mul,← sub_eq_add_neg]
    rw [abs_neg]
    exact Real.abs_sin_le_one _

theorem wrap (i : ℕ) : Real.sin (node i) = Real.sin (node (i%96)) := by
  have he : node i = node (i%96) + (i/96:ℕ) * (2*Real.pi) := by
    have h : ((i%96:ℕ):ℝ)+96*((i/96:ℕ):ℝ) = i := by exact_mod_cast Nat.mod_add_div i 96
    unfold node pitch
    linear_combination (-Real.pi/48)*h
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sine_le (i : ℕ) : |1000000000*Real.sin (node i) - sineInt i| ≤ 20000 := by
  have hi := Nat.mod_lt i (by decide : 0 < 96)
  have he : sineInt i = sineInt (i%96) := by simp [sineInt]
  rw [wrap,he]
  apply (rotate _ _ hi rfl).1.trans
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) (show i%96/2+2 ≤ 49 by omega)
  unfold Five.budget
  linarith only [hh]

theorem sine_abs (i : ℕ) : |(sineInt i:ℝ)| ≤ 1000000000 := by
  have h : ∀ j : Fin 96, |sineInt j.val| ≤ 1000000000 := by decide +kernel
  have he : sineInt i = sineInt (i%96) := by simp [sineInt]
  rw [he]
  exact_mod_cast h ⟨i%96,Nat.mod_lt _ (by decide)⟩

end
end VortexM2.Slate
