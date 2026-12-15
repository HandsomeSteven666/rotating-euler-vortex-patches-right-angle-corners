import VortexM2.FiveSines

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def node (i : ℕ) : ℝ := i * pitch

theorem next_node (i : ℕ) : node (i+1) = node i + pitch := by
  simp [node,add_mul]

theorem rotation (i : ℕ) (hi : i ≤ 48) :
    |scale*Real.sin (node i) - sample i| ≤ budget i ∧
    |scale*Real.cos (node i) - sample (i+12)| ≤ budget i := by
  induction i with
  | zero =>
    rw [show sample 0 = 0 by decide +kernel,show sample (0+12) = 1000000000 by decide +kernel]
    norm_num [node,budget,scale]
  | succ i ih =>
    obtain ⟨hs,hc⟩ := ih (by omega)
    obtain ⟨he,hf⟩ := step_bounds (steps i hi)
    rw [next_node,← budget_step,Real.sin_add,Real.cos_add]
    refine ⟨combine (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hs hc he,?_⟩
    rw [sub_eq_add_neg (_*Real.cos pitch),← neg_mul]
    have hn : |scale * -Real.sin (node i) - (-(sample i:ℝ))| ≤ budget i := by
      rw [mul_neg,neg_sub_neg,abs_sub_comm]
      exact hs
    apply combine (Real.abs_cos_le_one _) _ hc hn
    · rwa [neg_mul,← sub_eq_add_neg]
    rw [abs_neg]
    exact Real.abs_sin_le_one _

theorem periodic (i : ℕ) : Real.sin (node i) = Real.sin (node (i%48)) := by
  have he : node i = node (i%48) + (i/48:ℕ) * (2*Real.pi) := by
    have h : ((i%48:ℕ):ℝ)+48*((i/48:ℕ):ℝ) = i := by exact_mod_cast Nat.mod_add_div i 48
    unfold node pitch
    linear_combination (-Real.pi/24)*h
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_le (i : ℕ) : |scale * Real.sin (node i) - sample i| ≤ 20000 := by
  have hi := Nat.mod_lt i (by decide : 0 < 48)
  have he : sample i = sample (i%48) := by simp [sample]
  rw [periodic,he]
  exact (rotation _ hi.le).1.trans (budget_max hi.le)

theorem sample_small (i : ℕ) : |(sample i:ℝ)| ≤ scale := by
  have h : ∀ j : Fin 48, |sample j.val| ≤ 1000000000 := by decide +kernel
  have he : sample i = sample (i%48) := by simp [sample]
  rw [he,scale]
  exact_mod_cast h ⟨i%48,Nat.mod_lt _ (by decide)⟩

end
end VortexM2.Five
