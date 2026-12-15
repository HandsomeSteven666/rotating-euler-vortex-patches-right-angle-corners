import VortexM2.SlateEngine
import VortexM2.MeshFinite

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def Good (T g : ℕ) : Prop :=
  extract T 0 = 1000000000 ∧
  (∀ i : Fin 75, extract T i.val ≤ 1000000000) ∧
  (∀ i : Fin 74, extract T i.val * g ≤ extract T (i.val+1) * 1000000000 + 2000000000 ∧
     extract T (i.val+1) * 1000000000 ≤ extract T i.val * g + 2000000000)

instance (T g : ℕ) : Decidable (Good T g) := by unfold Good;infer_instance

theorem fracTab_ok : Good fracTab 986755162 := by decide +kernel
theorem intTab_ok : Good intTab 367879441 := by decide +kernel

theorem reciprocal (hp : 0 < p) (he : Real.exp x ∈ Icc p q)
    (ha : (1000000000:ℝ)/p ≤ y+1) (hb : y-1 ≤ (1000000000:ℝ)/q) :
    |1000000000 * Real.exp (-x) - y| ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,abs_le]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1000000000) hp he.1
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1000000000) (Real.exp_pos x) he.2
  constructor <;> linarith only [ha,hb,h₁,h₂]

theorem frac_ratio : |1000000000 * Real.exp (-(1/75)) - 986755162| ≤ 1 := by
  have h : Real.exp (1/75) ∈ Icc (10134226186/10000000000) (10134226187/10000000000) := by
    simpa using Arch.exp_bounds (arg := 1/75) (l := 10134226186/10000000000)
      (h := 10134226187/10000000000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact reciprocal (by norm_num) h (by norm_num) (by norm_num)

theorem int_ratio : |1000000000 * Real.exp (-1) - 367879441| ≤ 1 := by
  have h : Real.exp 1 ∈ Icc (27182818284/10000000000) (27182818285/10000000000) := by
    simpa using Arch.exp_bounds (arg := 1) (l := 27182818284/10000000000)
      (h := 27182818285/10000000000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact reciprocal (by norm_num) h (by norm_num) (by norm_num)

end
end VortexM2.Slate
