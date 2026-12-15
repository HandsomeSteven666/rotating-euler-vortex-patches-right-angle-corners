import VortexM2.SlateEstimate

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def point (i j k m : ℕ) : ℤ := bias + estimate i j k m

theorem point_mem (i j : ℕ) (hk : k₀ ≤ 48) (hm : m ≤ 90) :
    point i j k₀ m ∈ Icc 0 ceiling := by
  have hh := abs_le.mp (estimate_abs i j hk hm)
  unfold point bias ceiling
  unfold scale at *
  constructor <;> omega

def upper (v : ℤ) := ((v:ℝ) - bias)/(scale:ℝ) + 1/800

theorem upper_sample {v : ℤ} (hi : i ≤ 48) (hj : j ≤ 48) (hk : k₀ ≤ 48) (hm : m ≤ 90)
    (hv : point i j k₀ m ≤ v) : Mesh.sample i j k₀ m ≤ upper v := by
  have he := estimate_error hi hj hk hm
  have hp : (bias:ℝ) + (estimate i j k₀ m:ℝ) ≤ v := by exact_mod_cast hv
  rw [upper,← sub_le_iff_le_add,le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)]
  push_cast at he hp ⊢
  linarith only [he,hp]

def Pass (i j : ℕ) : Prop :=
  ∃ f g : ℕ → ℤ, (∑ n ∈ Finset.range 90, (f n + g n)) ≤ limit ∧
    ∀ n < 90, ∀ k ≤ 48, inside i j n k →
      point i j k n ≤ f n ∧ point i j k (n+1) ≤ g n

theorem sum_upper {f g : ℕ → ℤ} (h : (∑ n ∈ Finset.range 90, (f n + g n)) ≤ limit) :
    total (fun n => (upper (f n),upper (g n))) ≤ -69/1000 := by
  have e (n : ℕ) : upper (f n) + upper (g n) =
      ((f n + g n:ℤ):ℝ)/(scale:ℝ) + (2/800 - 2*(bias:ℝ)/scale) := by
    rw [upper,upper,Int.cast_add];ring
  have hh : (∑ n ∈ Finset.range 90, ((f n + g n:ℤ):ℝ)) ≤ (limit:ℝ) := by
    rw [← Int.cast_sum];exact_mod_cast h
  simp only [Mesh.total,e,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  unfold limit bias scale at *
  push_cast at hh ⊢
  linarith only [hh]

theorem pass_sound (hi : i ≤ 47) (hj : j ≤ 48) (h : Pass i j) : CheckedPair i j := by
  obtain ⟨f,g,hf,hu⟩ := h
  refine ⟨_,sum_upper hf,?_⟩
  intro n hn k hk he
  obtain ⟨ha,hb⟩ := hu n hn k hk he
  exact ⟨upper_sample (by omega) hj hk (by omega) ha,upper_sample (by omega) hj hk hn hb⟩

def All : Prop := ∀ i ≤ 47, ∀ j, i ≤ j → j ≤ 48 → Pass i j

theorem tests (h : All) : Mesh.Tests :=
  fun i hi j hl hu => pass_sound hi hu (h i hi j hl hu)

theorem four (h : All) : ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω :=
  Mesh.four (tests h)

end
end VortexM2.Slate
