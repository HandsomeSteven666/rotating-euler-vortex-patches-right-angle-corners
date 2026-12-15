import VortexM2.MeshAngular

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def valid (a b : ℝ) := 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi

def Cover (a b p : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f (heightMeasure roof) ∧ (∫ y, f y ∂heightMeasure roof) ≤ p ∧
    ∀ᵐ y ∂heightMeasure roof, ∀ r ∈ rangeAt a b y, adjusted a b y r ≤ f y

theorem fiber (ht : t ∈ Icc 0 1) (ha : share a₀ a₁) (hb : share b₀ b₁)
    (h₀ : valid a₀ b₀) (h₁ : valid a₁ b₁)
    (hr : r ∈ rangeAt (mix t a₀ a₁) (mix t b₀ b₁) y) :
    ∃ r₀ ∈ rangeAt a₀ b₀ y, ∃ r₁ ∈ rangeAt a₁ b₁ y, share r₀ r₁ ∧ mix t r₀ r₁ = r := by
  have hlo := above ht h₀.1 h₁.1
  have hmi := mix_mono ht h₀.2.1 h₁.2.1
  have hhi := below ht h₀.2.2 h₁.2.2
  unfold rangeAt at *
  by_cases h : y < low
  · simp only [if_pos h] at hr ⊢
    exact choose_r ht (by simpa using same 0) ha h₀.1 h₁.1
      (by rwa [equal]) ⟨hr.1,hr.2.trans (hmi.trans hhi)⟩
  simp only [if_neg h] at hr ⊢
  by_cases k : y < high
  · simp only [if_pos k] at hr ⊢
    exact choose_r ht ha hb h₀.2.1 h₁.2.1 hr ⟨hlo.trans hr.1,hr.2.trans hhi⟩
  simp only [if_neg k] at hr ⊢
  exact choose_r ht hb (by simpa using same 48) h₀.2.2 h₁.2.2
    (by rwa [equal]) ⟨(hlo.trans hmi).trans hr.1,hr.2⟩

theorem cover_mix (ht : t ∈ Icc 0 1) (ha : share a₀ a₁) (hb : share b₀ b₁)
    (h₀ : valid a₀ b₀) (h₁ : valid a₁ b₁) (h : Cover a₀ b₀ p) (k : Cover a₁ b₁ p) :
    Cover (mix t a₀ a₁) (mix t b₀ b₁) p := by
  obtain ⟨f,hi,hf,hf'⟩ := h
  obtain ⟨g,hj,hg,hg'⟩ := k
  refine ⟨fun y => mix t (f y) (g y),(hi.const_mul _).add (hj.const_mul _),?_,?_⟩
  · unfold mix
    rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
    exact below ht hf hg
  filter_upwards [hf',hg'] with y hy hz
  intro r hr
  obtain ⟨r₀,hr₀,r₁,hr₁,hs,rfl⟩ := fiber ht ha hb h₀ h₁ hr
  exact (mix_score ht ha hb hs y).trans (mix_mono ht (hy _ hr₀) (hz _ hr₁))

end
end VortexM2.Mesh
