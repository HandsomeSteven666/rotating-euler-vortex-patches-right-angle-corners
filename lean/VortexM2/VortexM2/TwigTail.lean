import VortexM2.TwigPower

open Set MeasureTheory Filter
namespace VortexM2.Twig
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

def base : ℝ := 32/3
def weight (n : ℕ) : ℝ := (n+1:ℝ)*base^n
def tol (n : ℕ) := weight n/2^80

theorem base_pos : 0 < base := by norm_num [base]
theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight base
  positivity

theorem tol_pos (n : ℕ) : 0 < tol n := div_pos (weight_pos n) (by norm_num)

theorem monotone : Monotone weight := by
  intro i j hij
  exact mul_le_mul (add_le_add_right (by exact_mod_cast hij : (i:ℝ) ≤ j) 1)
    (pow_le_pow_right₀ (by norm_num [base] : 1 ≤ base) hij)
    (pow_nonneg base_pos.le _) (by positivity)

theorem remove (hn : 14 ≤ n) :
    (3:ℝ)*(2/5)^(n+1) ≤ n*(tol n*128) := by
  have he : (14:ℝ) ≤ n := by exact_mod_cast hn
  have ht : tol 14 ≤ tol n := div_le_div_of_nonneg_right (monotone hn) (by norm_num)
  have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num)
    (Nat.add_le_add_right hn 1)
  have hc := mul_le_mul he (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 128))
    (mul_nonneg (tol_pos _).le (by norm_num)) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_trans (by norm_num [tol,weight,base]) hc)

theorem omit_high (hm : m ∈ Icc 2 3) (hf : Measurable F)
    (hh : h ∈ Ioc 0 Real.pi) (hn : 14 ≤ n) :
    |moment m F h (n+1)| ≤ weight n*(h*128/2^80) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_left _ hp
  exact (bound hm hf hh n).trans
    ((mul_le_mul_of_nonneg_right (remove hn) hh.1.le).trans_eq (by unfold tol;ring))

def approx (m : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => Sap.zero m h
  | n+1 => if n < 14 then h*Sap.bank m n h else 0

def Tested (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ n < 14, Sap.Chain m F n (tol n) (Sap.bank m n) Sap.floorAngle

theorem accurate (hm : m ∈ Icc 2 3) (hf : Measurable F)
    (hh : h ∈ Icc Sap.floorAngle Real.pi) (ht : Tested m F) (n : ℕ) :
    |moment m F h (n+1)-approx m h (n+1)| ≤ weight n*(h*128/2^80) := by
  rw [approx]
  split
  next hn =>
    exact ((ht n hn).approx (le_trans (by decide) hm.1) hf (tol_pos n).le hh).trans_eq
      (by unfold tol;ring)
  next hn =>
    rw [sub_zero]
    exact omit_high hm hf ⟨Sap.floor_pos.trans_le hh.1,hh.2⟩ (le_of_not_gt hn)

end
end VortexM2.Twig
