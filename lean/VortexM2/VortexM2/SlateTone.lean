import VortexM2.SlateExponents
import VortexM2.SlateWheel

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem damp_le {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (hn : n ≤ 24) :
    damp b m n ≤ 1000000000 :=
  (Nat.div_le_self _ _).trans (expInt_le (code_le hb hm hn))

theorem damp_error {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (hl : 0 < n) (hn : n ≤ 24) :
    |unit * wave (Mesh.level b) (Mesh.level m) n / (n:ℝ)^2 - damp b m n| ≤ 451/(n:ℝ)^2+1 := by
  have h := expInt_error (code_le hb hm hn)
  have ha := div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ))
  rw [← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_div] at ha
  rw [abs_of_nonneg (sq_nonneg (n:ℝ)),sub_div] at ha
  have g := divide (expInt (code b m n)) (n^2) (by positivity)
  rw [Nat.cast_pow] at g
  rw [wave_eq,damp]
  exact (abs_sub_le _ _ _).trans (add_le_add ha g)

theorem wave_small (b m n : ℕ) :
    |wave (Mesh.level b) (Mesh.level m) n| ≤ 1 := by
  rw [wave_eq,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

def tone (b z m n : ℕ) : ℝ :=
  Real.sin (node (n*z)) * wave (Mesh.level b) (Mesh.level m) n / (n:ℝ)^2

def toneInt (b z m n : ℕ) : ℤ := sineInt (n*z) * damp b m n

theorem tone_error {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (hl : 0 < n) (hn : n ≤ 24) (z : ℕ) :
    |unit^2 * tone b z m n - toneInt b z m n| ≤ 30000000000000*(1/(n:ℝ)) := by
  have h₁ := mul_le_mul (sine_le (n*z)) (wave_small b m n) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_one] at h₁
  have h₂ := mul_le_mul (sine_abs (n*z)) (damp_error hb hm hl hn) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₂
  have h₃ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ unit by norm_num [unit])) (sq_nonneg (n:ℝ))
  rw [← abs_of_nonneg (by norm_num [unit] : 0 ≤ unit),← abs_mul,
      ← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_div] at h₃
  rw [abs_of_nonneg (by norm_num [unit] : 0 ≤ unit),abs_of_nonneg (sq_nonneg (n:ℝ))] at h₃
  have hg := (abs_add_le _ _).trans (add_le_add h₃ h₂)
  have he : (1:ℝ) ≤ n := by exact_mod_cast hl
  have hf : (n:ℝ) ≤ 24 := by exact_mod_cast hn
  refine le_trans (le_of_eq ?_) (hg.trans ?_)
  · unfold tone toneInt unit
    push_cast
    congr 1
    ring
  unfold unit
  have hq : (0:ℝ) < n := by exact_mod_cast hl
  field_simp
  rw [div_le_div_iff₀ (by positivity) hq,sq,← mul_assoc (30000000000000:ℝ)]
  apply mul_le_mul_of_nonneg_right _ hq.le
  nlinarith only [he,hf,mul_le_mul_of_nonneg_left hf hq.le]

end
end VortexM2.Slate
