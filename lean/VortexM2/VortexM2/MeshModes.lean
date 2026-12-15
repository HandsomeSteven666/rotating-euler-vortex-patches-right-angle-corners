import VortexM2.MeshVariance

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

/-- The same frequency cutoff in every angular and height estimate. -/
def sum24 (f : ℕ → ℝ) := ∑ n ∈ Finset.range 24, f (n+1)

def mode (n : ℕ) (d r v : ℝ) := freq n d r * decay v ^ n
def modes (d r v : ℝ) := sum24 (fun n => mode n d r v)
def envelope (v : ℝ) := sum24 (fun n => decay v ^ n)
def pen (d r v : ℝ) := envelope v * (variance d + variance r)

theorem sum_linear {f g F : ℕ → ℝ} (a b : ℝ)
    (h : ∀ n, F n = a*f n + b*g n) :
    sum24 F = a*sum24 f + b*sum24 g := by
  unfold sum24
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]

theorem sum_cost {f g F k : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n →
    |F n - mix t (f n) (g n)| ≤ k n * c) :
    |sum24 F - mix t (sum24 f) (sum24 g)| ≤ sum24 k * c := by
  unfold mix sum24
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => h (n+1) (by omega))

theorem mode_eq (n : ℕ) (d r : ℝ) :
    freq n d r =
      (Real.sin (n*(r+d)) + Real.sin (n*(r-d))) / (n:ℝ)^2 := by
  rw [Five.freq,mul_add (n:ℝ),mul_sub (n:ℝ),Real.sin_add,Real.sin_sub]
  ring

theorem tone_error (ht : t ∈ Icc 0 1) (hn : 0 < n) :
    |freq n (mix t a₀ a₁) (mix t r₀ r₁) -
        mix t (freq n a₀ r₀) (freq n a₁ r₁)| ≤
      t*(1-t)*((a₁-a₀)^2+(r₁-r₀)^2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh (p q : ℝ) := Five.bend_sin ((n:ℝ)*p) (n*q) t ht
  have h₁ := hh (r₀+a₀) (r₁+a₁)
  have h₂ := hh (r₀-a₀) (r₁-a₁)
  rw [show (1-t)*(n*(r₀+a₀))+t*(n*(r₁+a₁)) = n*(mix t r₀ r₁ + mix t a₀ a₁) by
      unfold mix;ring,abs_le] at h₁
  rw [show (1-t)*(n*(r₀-a₀))+t*(n*(r₁-a₁)) = n*(mix t r₀ r₁ - mix t a₀ a₁) by
      unfold mix;ring,abs_le] at h₂
  rw [mode_eq,mode_eq,mode_eq,mix.eq_def t (_ / _) _,← mul_div_assoc,← mul_div_assoc,
    ← add_div,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp),
    div_le_iff₀ (sq_pos_of_pos hp),abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end
end VortexM2.Mesh
