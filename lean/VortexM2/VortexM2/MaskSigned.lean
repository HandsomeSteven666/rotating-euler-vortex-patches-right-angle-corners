import VortexM2.MaskFilter

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly)
open Density (mass mass_pos)

def pack (k : ℕ) : Poly → ℤ
  | [] => 0
  | a::p => a+(radix k:ℤ)*pack k p

variable {v w z₁ B₁ x₁ : ℤ} {p₁ : Poly} {q l : ℕ}

theorem unique (hz : 0 < B₁) (hv : 2*|v| < B₁) (hw : 2*|w| < B₁)
    (he : v + B₁*z₁ = w + B₁*x₁) : v = w ∧ z₁ = x₁ := by
  have ha : |v-w| < B₁ := (abs_sub _ _).trans_lt (by linarith only [hv,hw])
  have hb : z₁ = x₁ := by
    by_contra hn
    have hp : 1 ≤ |x₁-z₁| := Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
    rw [show v-w = B₁*(x₁-z₁) by linarith only [he],abs_mul,abs_of_pos hz] at ha
    exact (not_le.mpr ha) (le_mul_of_one_le_right hz.le hp)
  exact ⟨by rw [hb] at he;exact add_right_cancel he,hb⟩

theorem no_digits (hc : 2*mass p₁ < radix k) (he : pack k p₁ = 0) : mass p₁ = 0 := by
  induction p₁ with
  | nil => rfl
  | cons a p ih =>
    have hh := mass_pos p
    rw [mass] at hc ⊢
    rw [pack] at he
    have hp : (0:ℤ) < radix k := by unfold radix;positivity
    have hu := unique (v:=a) (w:=0) (z₁:=pack k p) (x₁:=0) hp (by rw [← Int.natCast_natAbs];omega)
      (by rw [abs_zero,mul_zero];exact hp) (by simpa using he)
    rw [hu.1,ih (by omega) hu.2]
    norm_num

theorem digit_limit (hk : 0 < k) (hq : 2*q < radix k)
    (hc : 2*mass p₁ < radix k) (hx : Check k n (2*q-1) l)
    (he : pack k p₁+(q:ℤ)*spread k n = l) : mass p₁ ≤ (n:ℤ)*q := by
  induction n generalizing p₁ l with
  | zero =>
    have hz : pack k p₁ = 0 := by simpa [hx.done,spread] using he
    rw [no_digits hc hz]
    simp
  | succ n ih =>
    cases p₁ with
    | nil => rw [mass];positivity
    | cons a p =>
      obtain ⟨hl,hh⟩ := hx.pop hk (by omega)
      have hp := mass_pos p
      rw [mass] at hc ⊢
      have hb : 0 < (radix k:ℤ) := by unfold radix;positivity
      rw [pack,step hk] at he
      push_cast at he
      have he' : (l % radix k:ℕ) + (radix k:ℤ)*(l / radix k:ℕ) = l := by
        exact_mod_cast Nat.mod_add_div l (radix k)
      have hu := unique (v:=a) (w:=(l % radix k:ℕ) - (q:ℤ))
        (z₁:=pack k p+(q:ℤ)*spread k n) (x₁:=(l / radix k:ℕ)) hb (by rw [← Int.natCast_natAbs];omega)
        (by rw [← abs_of_pos (by decide : (0:ℤ)<2),← abs_mul,abs_lt];constructor <;> omega)
        (by linarith only [he,he'])
      have ht := ih (by omega : 2*mass p < radix k) hh hu.2
      rw [Nat.cast_succ,add_mul,one_mul]
      omega

end
end VortexM2.Mask
