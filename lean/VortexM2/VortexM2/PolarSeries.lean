import VortexM2.PolarTaylor

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def alt (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => scale / (2*k+1) - alt a b n (k+1)*a/b

def angle (a b : ℕ) := alt (a*a) (b*b) 14 0 * a / b

theorem alt_le (a b n k : ℕ) : alt a b n k ≤ scale/(2*k+1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.sub_le _ _

theorem no_underflow (h : a' ≤ b') (hb : 0 < b') (n k : ℕ) :
    alt a' b' n (k+1)*a'/b' ≤ scale/(2*k+1) := by
  have hd : alt a' b' n (k+1)*a'/b' ≤ alt a' b' n (k+1)*b'/b' :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_div_cancel _ hb] at hd
  exact hd.trans ((alt_le _ _ _ _).trans (Nat.div_le_div_left (by omega) (by omega)))

theorem alt_error (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/2)) :
    |(scale:ℝ) * oddSum (-x) n k - (alt a' b' n k : ℝ)| ≤ 4 := by
  have hh : a' ≤ b' := by
    have hp : (0:ℝ) < b' := by exact_mod_cast hb
    have he : (a':ℝ)/b' ≤ 1 := hx.symm.trans_le (hm.2.trans (by norm_num))
    rw [div_le_iff₀ hp, one_mul] at he
    exact_mod_cast he
  induction n generalizing k with
  | zero => simp [LogFit.odd_zero,alt]
  | succ n ih =>
    have h₀ := LogFit.div_error scale (by omega : 0 < 2*k+1)
    have h₁ := LogFit.div_error (alt a' b' n (k+1) * a') hb
    push_cast at h₀ h₁
    have h₂ : |((scale:ℝ) * oddSum (-x) n (k+1) - alt a' b' n (k+1)) * x| ≤ 4*(1/2) := by
      rw [abs_mul, abs_of_nonneg hm.1]
      exact mul_le_mul ih hm.2 hm.1 (by norm_num)
    rw [mul_div_assoc, ← hx] at h₁
    rw [LogFit.odd_step, alt, Nat.cast_sub (no_underflow hh hb n k),
      mul_add, ← mul_div_assoc, mul_one]
    rw [abs_le] at h₀ h₁ h₂ ⊢
    constructor <;> linarith only [h₀,h₁,h₂]

end
end VortexM2.Polar
