import VortexM2.FourthBudget

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem wp (ht : t ∈ window) : 0 ≤ t := by linarith [ht.1]

theorem endpoints (ht : t ∈ window) (hn : 0 < n) :
    moment 0 t 0 n ∈ Icc 0 (1/(n:ℝ)) ∧ moment 0 t t n ∈ Icc 0 (1/(n:ℝ)) :=
  ⟨moment_mem ⟨le_rfl,wp ht,Or.inr le_rfl⟩ hn, moment_mem ⟨le_rfl,wp ht,Or.inl le_rfl⟩ hn⟩

theorem one (ht : t ∈ window) : |coef t 1| ≤ 7/6 := by
  obtain ⟨a,b⟩ := endpoints ht (by decide : 0 < 1)
  rw [coef,pow_one,neg_one_mul,sub_neg_eq_add,abs_of_nonneg (add_nonneg a.1 b.1)]
  rw [left_moment (wp ht),right_moment (wp ht) (by decide)]
  norm_num
  have hp : 0 < drop t := Real.exp_pos _
  linarith only [sq_nonneg (drop t-1/2),pow_nonneg hp.le 3]

theorem two (ht : t ∈ window) : |coef t 2| ≤ 1/3 := by
  have h := drop_range ht
  have hp : 0 ≤ drop t := (Real.exp_pos _).le
  have hh := pow_le_pow_left₀ hp h.2 4
  have hh' := pow_le_pow_left₀ hp h.2 5
  rw [coef,left_moment (wp ht),right_moment (wp ht) (by decide)]
  norm_num
  rw [abs_le]
  constructor <;> linarith only [hh,hh',h.1,h.2,pow_nonneg hp 4,pow_nonneg hp 5]

theorem three (ht : t ∈ window) : |coef t 3| ≤ 5/9 := by
  obtain ⟨a,b⟩ := endpoints ht (by decide : 0 < 3)
  have hh : coef t 3 = moment 0 t 0 3 + moment 0 t t 3 := by norm_num [coef]
  rw [hh,abs_of_nonneg (add_nonneg a.1 b.1),right_moment (wp ht) (by decide)]
  norm_num at a ⊢
  linarith only [a.2,(drop_range ht).2,pow_nonneg (show 0 ≤ drop t from (Real.exp_pos _).le) 6]

theorem four (ht : t ∈ window) : |coef t 4| ≤ 1/4 := by
  obtain ⟨a,b⟩ := endpoints ht (by decide : 0 < 4)
  norm_num [coef] at a b ⊢
  rw [abs_le]
  constructor <;> linarith

end
end VortexM2.Fourth
