import VortexM2.MeshHeight

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def level (n : ℕ) := (n:ℝ)*(2/75)
def slab (n : ℕ) := Ioc (level n) (level (n+1))

theorem level_step (n : ℕ) : level (n+1) - level n = 2/75 := by
  unfold level;push_cast;ring

theorem increasing : Monotone level := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

@[simp] theorem ground : level 0 = 0 := by simp [level]
@[simp] theorem first : level 25 = low := by norm_num [level,low]
@[simp] theorem second : level 40 = high := by norm_num [level,high]
@[simp] theorem top : level 90 = roof := by norm_num [level,roof]

theorem segment_ok (h : n < 90) : segment (level n) (level (n+1)) := by
  have H (k : ℕ) : level (n+1) ≤ level k ∨ level k ≤ level n :=
    (lt_or_ge n k).imp (fun he => increasing he) (fun he => increasing he)
  exact ⟨ground.symm.trans_le (increasing (Nat.zero_le _)),increasing (by omega),
    (increasing h).trans_eq top,by simpa using H 25,by simpa using H 40⟩

theorem find_slab (h : y ∈ Ioc 0 (level m)) : ∃ n < m, y ∈ slab n := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rcases le_or_gt y (level m) with he|he
    · obtain ⟨n,hn,hu⟩ := ih ⟨h.1,he⟩
      exact ⟨n,by omega,hu⟩
    exact ⟨m,by omega,he,h.2⟩

theorem unique_slab (h : y ∈ slab n) (g : y ∈ slab m) : n = m := by
  rcases lt_trichotomy n m with h'|h'|h'
  · exact False.elim (g.1.not_le (h.2.trans (increasing h')))
  · exact h'
  exact False.elim (h.1.not_le (g.2.trans (increasing h')))

theorem index_mono (h : node i ≤ node j) : i ≤ j := by
  exact Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right h hp)

def inside (i j n k : ℕ) : Prop :=
  if n < 25 then k ≤ i else if n < 40 then i ≤ k ∧ k ≤ j else j ≤ k

theorem slab_range (hy : Rim.RegularY y) (hn : y ∈ slab n)
    (h : node k₀ ∈ rangeAt (node i) (node j) y) : inside i j n k₀ := by
  have he (z : ℕ) (hz : level z ≠ y) : y < level z ↔ n < z := by
    constructor
    · intro hh
      exact lt_of_not_ge (fun hm => hh.not_le ((increasing hm).trans hn.1.le))
    exact fun hm => lt_of_le_of_ne (hn.2.trans (increasing hm)) hz.symm
  have h₁ := he 25 (by rw [first];exact hy.2.2.1)
  have h₂ := he 40 (by rw [second];exact hy.2.2.2)
  rw [first] at h₁
  rw [second] at h₂
  rw [rangeAt,if_congr h₁ rfl (if_congr h₂ rfl rfl)] at h
  unfold inside
  split_ifs at h ⊢
  · exact index_mono h.2
  · exact ⟨index_mono h.1,index_mono h.2⟩
  exact index_mono h.1

end
end VortexM2.Mesh
