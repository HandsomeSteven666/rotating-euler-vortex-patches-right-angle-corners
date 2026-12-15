import VortexM2.LogFitSeries

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}

open Fine (scale scale_pos)

def horner (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => scale / (2*k+1) + horner a b n (k+1) * a / b

def approx (a b n : ℕ) : ℕ :=
  horner (a*a) (b*b) n 0 * (2*a) / b

theorem div_error (a : ℕ) (hb : 0 < b') :
    |(a:ℝ) / b' - ((a / b' : ℕ):ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have he : ((a / b' : ℕ):ℝ) * b' ≤ a := by exact_mod_cast Nat.div_mul_le_self a b'
  have ht : (a:ℝ) < ((a / b' : ℕ):ℝ) * b' + b' := by
    exact_mod_cast Nat.lt_div_mul_add hb
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr he)), sub_le_iff_le_add,
    div_le_iff₀ hp, add_mul, one_mul, add_comm]
  exact ht.le

theorem horner_error (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/2)) :
    |(scale:ℝ) * oddSum x n k - (horner a' b' n k : ℝ)| ≤ 4 := by
  induction n generalizing k with
  | zero => simp [odd_zero,horner]
  | succ n ih =>
    have h₀ := div_error scale (by omega : 0 < 2*k+1)
    have h₁ := div_error (horner a' b' n (k+1) * a') hb
    push_cast at h₀ h₁
    have h₂ : |((scale:ℝ) * oddSum x n (k+1) - horner a' b' n (k+1)) * x| ≤ 4*(1/2) := by
      rw [abs_mul, abs_of_nonneg hm.1]
      exact mul_le_mul ih hm.2 hm.1 (by norm_num)
    rw [mul_div_assoc, ← hx] at h₁
    rw [odd_step, horner, Nat.cast_add, mul_add, ← mul_div_assoc, mul_one]
    rw [abs_le] at h₀ h₁ h₂ ⊢
    constructor <;> linarith only [h₀,h₁,h₂]

end
end VortexM2.LogFit
