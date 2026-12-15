import VortexM2.MeshCover

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem node_nn (i : ℕ) : 0 ≤ node i := nzero.symm.trans_le (order (Nat.zero_le _))
theorem node_le (h : i ≤ 48) : node i ≤ Real.pi := (order h).trans_eq endpt

theorem extend (h : ∀ i ≤ 47, ∀ j, i ≤ j → j ≤ 48 → Cover (node i) (node j) p)
    (ha : a ∈ Ioc 0 (Real.pi-1/10)) (hb : b ∈ Icc a Real.pi) : Cover a b p := by
  have row (i : ℕ) (hi : i ≤ 47) (x : ℝ) (hx : x ∈ Icc (node i) Real.pi) :
      Cover (node i) x p := by
    obtain ⟨j,hl,hu,he⟩ := locate (show i < 48 by omega) (show x ∈ Icc (node i) (node 48) by simpa)
    obtain ⟨t,ht,rfl⟩ := blend he
    have le : i ≤ j+1 := by omega
    simpa only [equal] using cover_mix ht (same i) (adjacent j)
      ⟨node_nn _,order hl,node_le (by omega)⟩ ⟨node_nn _,order le,node_le hu⟩
      (h _ hi _ hl (by omega)) (h _ hi _ le hu)
  obtain ⟨i,_,hi,he⟩ := locate (show 0 < 47 by decide)
    (show a ∈ Icc (node 0) (node 47) from ⟨nzero.trans_le ha.1.le,ha.2.trans near⟩)
  obtain ⟨t,ht,rfl⟩ := blend he
  have hp : share Real.pi Real.pi := by simpa using same 48
  have hl := node_le (show i ≤ 48 by omega)
  have hu := node_le (show i+1 ≤ 48 by omega)
  obtain ⟨b₀,h₀,b₁,h₁,hs,rfl⟩ := choose_r ht (adjacent i) hp hl hu
    (show b ∈ Icc _ (mix t Real.pi Real.pi) by rw [equal];exact hb)
    ⟨ha.1.le.trans hb.1,hb.2⟩
  exact cover_mix ht (adjacent i) hs ⟨node_nn _,h₀⟩ ⟨node_nn _,h₁⟩
    (row _ (by omega) _ h₀) (row _ hi _ h₁)

def GridAt (i j : ℕ) (p : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f (heightMeasure roof) ∧ (∫ y, f y ∂heightMeasure roof) ≤ p ∧
    ∀ᵐ y ∂heightMeasure roof, ∀ k ≤ 48, node k ∈ rangeAt (node i) (node j) y →
      weight 4 y * score (node i) (node j) y (node k) ≤ f y

def AngularGrid (p : ℝ) : Prop := ∀ i ≤ 47, ∀ j, i ≤ j → j ≤ 48 → GridAt i j p

theorem radial (h₀ : m ≤ n) (h₁ : n ≤ 48)
    (h : ∀ k ≤ 48, node k ∈ Icc (node m) (node n) →
      weight 4 y * score (node i) (node j) y (node k) ≤ p)
    (hr : r ∈ Icc (node m) (node n)) : adjusted (node i) (node j) y r ≤ p := by
  rcases h₀.eq_or_lt with e|e
  · subst m
    rw [le_antisymm hr.2 hr.1,grid_adjust]
    exact h _ h₁ ⟨le_rfl,le_rfl⟩
  obtain ⟨k,hl,hu,he⟩ := locate e hr
  obtain ⟨t,ht,rfl⟩ := blend he
  have hm := mix_score ht (same i) (same j) (adjacent k) y
  rw [equal,equal,grid_adjust,grid_adjust] at hm
  exact hm.trans (below ht (h _ (by omega) ⟨order hl,order (by omega)⟩)
    (h _ (by omega) ⟨order (by omega),order hu⟩))

theorem angular (h : AngularGrid p) (ha : a ∈ Ioc 0 (Real.pi-1/10)) (hb : b ∈ Icc a Real.pi) :
    Cover a b p := by
  refine extend ?_ ha hb
  intro i hi j hl hu
  obtain ⟨f,hf,hg,hh⟩ := h _ hi _ hl hu
  refine ⟨f,hf,hg,?_⟩
  filter_upwards [hh] with y hy
  unfold rangeAt at *
  by_cases he : y < low
  · simp only [if_pos he,← nzero] at hy ⊢
    exact fun _ hr => radial (Nat.zero_le i) (by omega) hy hr
  simp only [if_neg he] at hy ⊢
  by_cases hk : y < high
  · simp only [if_pos hk] at hy ⊢
    exact fun _ hr => radial hl hu hy hr
  simp only [if_neg hk,← endpt] at hy ⊢
  exact fun _ hr => radial hu le_rfl hy hr

end
end VortexM2.Mesh
